import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c420M : Machine 4 := unpackMachine4 24768788477
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f403fd003c4033103cc40f3d0c03033f00ffc030f0000c330300f3c0c031
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffcc0ff03f0c0f3f333ff00030330c33c2300080cc203f0833c3
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 448796477
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4300c300c403310f3c033f0000c330300c3c03ff0
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3c000c0cc30cf0c0ffd03cf4c0fd00ff4c002
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 3136692477
noncomputable def c422tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c03030cc0c30330
noncomputable def c422tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc33c30c0cc33030cfccc0300c00c30c30c
noncomputable def c422tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c422tlll c422tllr
noncomputable def c422tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f1c03c4c031fcc300031c00c7c031
noncomputable def c422tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0337fcf1003373cf1333c7ccf10f3c4fcf1
noncomputable def c422tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c422tlrl c422tlrr
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c422tll c422tlr
noncomputable def c422trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3343ccdcf334cccdf03340ccdc3337cccd
noncomputable def c422trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333080cc2c3308c0c23000800c2c030bc0c2
noncomputable def c422trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c422trll c422trlr
noncomputable def c422trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf003fc00c3003c000cc003f000f3003
noncomputable def c422trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c3ff00f00c3f300f3003fc00f0c03cf00f
noncomputable def c422trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c422trrl c422trrr
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249026) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c422t⟩
theorem c422tlll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlll.values = true := by
  decide +kernel
theorem c422tllr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tllr.values = true := by
  decide +kernel
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c422tlll c422tllr (by decide +kernel) c422tlll_closed c422tllr_closed
theorem c422tlrl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlrl.values = true := by
  decide +kernel
theorem c422tlrr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlrr.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c422tlrl c422tlrr (by decide +kernel) c422tlrl_closed c422tlrr_closed
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trll.values = true := by
  decide +kernel
theorem c422trlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trlr.values = true := by
  decide +kernel
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c422trll c422trlr (by decide +kernel) c422trll_closed c422trlr_closed
theorem c422trrl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trrl.values = true := by
  decide +kernel
theorem c422trrr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trrr.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c422trrl c422trrr (by decide +kernel) c422trrl_closed c422trrr_closed
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249026) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 3136708477
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3023300803020333400f100334c002000c4300c0f0303c30000c030300ccc00c31
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0330f0cc30030f030330c0f00c30f00f0c033300c3003c000cc0030300c0303
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 3136716477
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33008c3020333400f100334c002000c4300c0f0303c30000c030300ccc00c31
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc30003cc30300c0f0303c030f0c033300c3003c000cc0030300c3c03
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 3136788477
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002030803d03f70fd00c40f100c0c3030330f1
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00fc03c0cf000f0030f0b3c23f08c03
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 3136796477
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33008cf02033f400f1003f4c002000c4300c0f0303c30000c030300fcc00c31
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c30003ccf0303c0f0f0300f0f0c033300c3003c000cc0030300c3c03
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 8256644477
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0030c00cc002000c0300c003c70003
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 9536692477
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c400d03c70f133c703130c7f0ccc30f0c00c7c31
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c428tll c428tlr
noncomputable def c428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2c008302cc08ccdf3340cd3037c0dc334002
noncomputable def c428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f0c3c00fc03cc0f0c0f303c00cc03f00c0c3
noncomputable def c428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c428trl c428trr
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428trl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trl.values = true := by
  decide +kernel
theorem c428trr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trr.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c428trl c428trr (by decide +kernel) c428trl_closed c428trr_closed
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 9536708477
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3020000ccc0200334c00200c083c0c000c43c30000c030300c03000f1
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030c000fc0c0cc3030030ccc030f00c0c033000c3003c300c0303
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 9536788477
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1003f4003100cc40f310cfc03ff0000c030300c3c0300c
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c30030003c00cf03f0b000303ff4c00200f08c003
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 10816644477
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f000f003300c002c0080f100c0c0cc3c4c02
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 14656692477
noncomputable def c432tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x551a0003680002a37c50c000b8df1430002800050c00000000601546800018000018df0600002837c50c
noncomputable def c432tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2bd48df2f41ef5037cbd001548df2f40055037cbd0015401f2f40af5007cbd07bd401f2f40af5037cbd0
noncomputable def c432tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2551287232) c432tlll c432tllr
noncomputable def c432tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2bde8df1571ef7837c55c015e8df1570057837c55c015e01f1570af7807c55c7bde01f1570af7837c55c
noncomputable def c432tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15e3e5dea40006f83281000a3e5dea55468008de0015f8df1570af7e37c55c7bdf8df15700000003281
noncomputable def c432tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128059286876) c432tlrl c432tlrr
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127388199888) c432tll c432tlr
noncomputable def c432trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa8006f8d4aaa0003e357aa8000f8d4af7ef977a97bde3e5dea4002ef977a9015fbe5dea5ef7ef977a9
noncomputable def c432trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2bd4006e9c9ef50003a720154006e9c805500003022aa8046f8d5eaa011be3500008c6f934af50003a72
noncomputable def c432trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107218443829) c432trll c432trlr
noncomputable def c432trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7aa80001a3def5231ba722a8c000100c055231ba720154046e9c8af5011ba727bd4046e9c8af5231ba72
noncomputable def c432trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7aa80461bbdeaa00086ef2aa80461bbdeaa00006ef0154002306c002811882b2aa80001bbcaaa00086ef
noncomputable def c432trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36768151) c432trrl c432trrr
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127351102066) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753648891817) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18df11be037c00f88c6c08d801b023000200018000), (unpackWindows 10 3 5 0x1eaa15547bde57bc057bdea2bd402a80028000), c432t⟩
theorem c432tlll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlll.values = true := by
  decide +kernel
theorem c432tllr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tllr.values = true := by
  decide +kernel
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2551287232) c432tlll c432tllr (by decide +kernel) c432tlll_closed c432tllr_closed
theorem c432tlrl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlrl.values = true := by
  decide +kernel
theorem c432tlrr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlrr.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128059286876) c432tlrl c432tlrr (by decide +kernel) c432tlrl_closed c432tlrr_closed
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127388199888) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trll.values = true := by
  decide +kernel
theorem c432trlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trlr.values = true := by
  decide +kernel
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107218443829) c432trll c432trlr (by decide +kernel) c432trll_closed c432trlr_closed
theorem c432trrl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trrl.values = true := by
  decide +kernel
theorem c432trrr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trrr.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36768151) c432trrl c432trrr (by decide +kernel) c432trrl_closed c432trrr_closed
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127351102066) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753648891817) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 14656708477
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c08000330008cc0200c083c0c003c43c30000c030300c03000cd
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030c003fc0c0cc3030030ccc030f00c0c033000c3003c300c0303
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 14656788477
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fdc0080f100c0c3030330f1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc033f08003c00c03f
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 14656796477
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000330008cc0233c083c0c003c43c30000c030300c03000fd
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3000ff0f0333c0c03c33300c3c030c00c0c03c300c0f03
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 15936692477
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fc003c0080c2c00f0f130c40f10c30030f0c0c0ccc30ccd
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 15936716477
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3c4cf1f3c4c31f0c4c0c00c3c30f0300f1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfc03fc0fcc03000f003f00cc3f
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 15936796477
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0fc3ff300c003c00c03f33f40f1c3c4c0c00c3c3030c7002
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 21066244477
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55220cc3e015509330f8aac0110a320000c78ca0405500003022ab1684a8c8002c18f50c000b263d430000498f18000000000600000418f180000a00014300000003281
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1548b4258c05542d096356290b42d2caac01168532ab1685a14c002da1262b56280022d0c055000881b00008831e5c000424c797000a04418ad58a22d0b4b
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730949747715) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb42c045ad0942d045a004424c7c18f849888300040000), (unpackWindows 4 3 5 0x2ab002a80028000), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730949747715) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 21069444477
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f3003b00033000c00f100fc4300c000c000f00c330c002
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 21082244477
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003000ff00030c008c00e3000c00f100fc4300c000c000f00c330c002
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 21085444477
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f3003b00033000c00f100fc4300c000c000f00c330c002
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 21111044477
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000800f10c3c403f13c03000cc000c000f00c03030cc
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f0c00cf003000fcc003000f8c03ec000fc003
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 21117444477
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0020f33000f100fc4300c000c000f0033c030cc
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3cc3000fc300330cfb00033000c30c3
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 22336644477
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0030c00cc002000c0300c003c70003
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 23616644477
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0033308003300f00203080f100c0c0cc3c70c2
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 755868477
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3cf00fc30f000c0c3003c0cf0
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7cccffc0c0c3330fcc
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdcfc4ff1ffc70cd
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3fecff80fec00803ec0fb0fe
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1984692477
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c003cc0c2c0334c002f0308fcf1ff3c43cf1333c7ccf1cf3c400cd
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 3264692477
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcc33330c3cc3000310c030c330f0cc00330000c03030c0cc0330c
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000f3030b00cd3000bc0c2ff3c73cf13f3c7ccf1c33c4ccf10f3c400cd
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 4544692477
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf1c03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000ff0308c002303080033c0337fcf1003373cf1f33c43cf13f3c40002
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 5824692477
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000ff0308c00230308003300334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 8384692477
noncomputable def c452tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cc0cc0c330f0cc03030000c0c030f00c00330
noncomputable def c452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c400f1c03c4f30cfc030330cccc33f30c
noncomputable def c452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c452tll c452tlr
noncomputable def c452trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf1f33c43cf1cf3c70cf13c3c7f0f1033c4ccf1
noncomputable def c452trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003fc0c2c00cfc0020033700cd30008c0c2
noncomputable def c452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c452trl c452trr
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c452t⟩
theorem c452tll_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tll.values = true := by
  decide +kernel
theorem c452tlr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tlr.values = true := by
  decide +kernel
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c452tll c452tlr (by decide +kernel) c452tll_closed c452tlr_closed
theorem c452trl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452trl.values = true := by
  decide +kernel
theorem c452trr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452trr.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c452trl c452trr (by decide +kernel) c452trl_closed c452trr_closed
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 9664692477
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c33030c30c30300c3ccc3f33000c30333030cc3c33000cc000300c0c33030c0cc33330
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf1c03c40cf1f30c70c31330c400f1f00c70031300c7f30cccc30f30c000c40c31
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ccdf33343ccdc3337c0cd03334cccdc0337fcf1003373cf1f33c43cf13f3c4c0cd
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030fc003c030fc00ccccc2f3308000f03308c0c2f030800c2ff334c002c030b0cc2
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 10944692477
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000f30308c002f000bc0c200334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 12224692477
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30c00c33030cfccc333303ccc0300cf0cc3033030cc33030000c0303000cc03330
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c4f30c0cc33330cfcc330cf1
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c2c0308c0c230008fccdff33400c20f334cccdf33340ccd30337c0cdc33373ccd
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030fc003c030ff30cf0c33330cc000ff00cf0033300cfccc2c3308ccc2000cc0c33
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 14784692477
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c00fcc0c2c0334c002f0308fcf1ff3c43cf1333c7ccf1cf3c400cd
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 16064692477
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c30cc3c3300c0300330000c030303c0c30330
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1fcc303031003c7330c30c33c30c0cc30f30c
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd3f3c7fcf1003343cf1c33c4ccf1f33c73cf1
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003ff030b0033000ff00c2cc334c00200308c0c2
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 17344692477
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c33030c30c30300c3ccc3f33000c30333030cc3c33000cc000300c0c33030c0cc33330
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cdff3c400cdcf3c7ccf10f3c4fcf1c33c700f1033c7f30cccc30f30c003c4ccf1
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf030b00c23030b300230008300200308fccd0f3373ccd33337c0cd033370ccdf3337fccd
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f00cff033fc00fcc033000fcc03fcf30bccc20f30b0cc2cc3080cc23330b0033
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 18624692477
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c30cc3c3300c0300330000c030303c0c30330
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1fcc3000f1c03c7330c30c33c30c0cc30f30c
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdff3c400cdc03373cf1333c7ccf10f3c4fcf1
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003fc00cc3033000fcc0c23000800c2c030bc0c2
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 22464692477
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f1003c700f13cc30330cccc33f30c0c030c330f0cc00330000c03030c0cc3300c
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003ff030b00333000800cdc0334c0c23f3c43cf1cf3c4ccf1033c70cf1f33c7fcf1
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 23744692477
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40cf1fcc33330c3cc3000f10c030c330f0cc00330000c03030c0cc0330c
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c00fcc0c2c0334c002f0308fcf1ff3c43cf1333c7ccf1cf3c400cd
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 25024692477
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c700f13cc30330cccc33f30c0c030c330f0cc00330000c03030c0cc3300c
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f303cfc0f3f0308c0023030b003300334fcf1ff3c43cf1333c7ccf1cf3c700cd
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 704708477
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f33c08302cc08033c3370f10334c0c00c0c3003c7002
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 10944716477
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3400cd0c03000f1c03c700cd
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cf0c0233008c002c3f34cfcd0ff340c02
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3c3f3303c3f0f33c0cccc33303ccccf33
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 23744716477
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3400cd0c03000f1c03c700cd
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cf0cc233308c002c3f34cfcd0ff340cc2
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cfc3f3303cff0f33c0cccc33303ccccf33
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 755948477
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7fcc03c70f10f333ccc330cccf330fcc
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7002c3f43fd3fc7ff103f73fd
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 707972477
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc000c30333f000c0c300fc0ff0
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4fccf3303cccf33fcc
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff103f43fd
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cecf380cec00800ec03b0ce
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 711172477
noncomputable def c468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c468tll c468tlr
noncomputable def c468trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc40fd
noncomputable def c468trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cecf380cefff7002c03b0ce
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tll.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tlr.values = true := by
  decide +kernel
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468trl.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468trr.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 714372477
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff030333f000c0c300fc0ff0
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7fcc0f333cc3f300f1
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c469tll c469tlr
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cecf380ce003b00ec3380023ff7ffd0ff7ff103f70fdcff7002
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 727172477
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7c310cc73313f33fccf3303cccf30c31
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ce0f3b3cec00b00ecff4ffdfff40ce
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 730372477
noncomputable def c471tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3333ccccfc0ff000c0c300fc3ff0
noncomputable def c471tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f13f33fcc03c73f1
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c471tll c471tlr
noncomputable def c471trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c008c02cff4ffdfff7c02
noncomputable def c471trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3cf38033033b0ce0f3b033
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tll.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tlr.values = true := by
  decide +kernel
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471trl.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471trr.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 733572477
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13f33fccf3303cccf300f1
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038ffdfff7002f3f43fd03f70fd33f73fd
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf3300ccc33c3383cecf3bc33
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 739972477
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff30cccffc0c0ccfc003030c03f03fc3ccc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330ffb3fe03fb002c0fb0fe3ff43fdcff40fd3fc7ff1c3f7ffd
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 743172477
noncomputable def c474tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333ff030300cc0fc33f000c0c30f0c0ff0
noncomputable def c474tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4fccf3303cccf33fcc
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c474tll c474tlr
noncomputable def c474trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff130f70fd
noncomputable def c474trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f83fecffb03efff700200f80fe
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tll.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tlr.values = true := by
  decide +kernel
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trl.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trr.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 746372477
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3333ccccfc0ff000c0c300fc3ff0
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f13f33fcc03c43f1
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc02c0f8c3efff70020ff73fd3ff4c02
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333ffbffe00cc3fec3f8cfef3fb3fe
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 755972477
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c0c3033c03f0
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c476tll c476tlr
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3fecff80fec00b03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 759172477
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033ff030333f000c0c300fc0ff0
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4fccf3303cccf33fcc
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3fecff80fefff7002c0fb0fe
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 765572477
noncomputable def c478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccffc0c0cf0333f000c0c300fc0ff0
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7fcc0f333cc3f300f1
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfefff7002c0fb3fd03f70fd0ff4ffd
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf30ffb3fe00cfcf3
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c478t⟩
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tll.values = true := by
  decide +kernel
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 707980477
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf002c0380fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 711180477
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0380fdcfc4ff1ffc70fd
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 714380477
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c0c303033ccc
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c03b0fd3fc7ff103f4002
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 717580477
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf002c0380fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
