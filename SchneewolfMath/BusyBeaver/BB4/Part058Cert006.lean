import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c851M : Machine 4 := unpackMachine4 25345837247
noncomputable def c851tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3330f0cc0333030cc00333c0cccc330f00c3c30003c03cc0000003c000fc0000300fc0c
noncomputable def c851tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c0dcc0340c0df0037000d30034300d03cc40331f0cc7c031ccf300031f30c4000d
noncomputable def c851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c851tll c851tlr
noncomputable def c851trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f2cccc830f20f0c83032cc0cb3c32ccc37030d0cc373c0df30343c0d00c34c0cd
noncomputable def c851trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc3ff00fc0c3f3c3cf3333003cc003ff30ccf033030cc3033000cfc033cc0cc3333
noncomputable def c851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c851trl c851trr
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 5 3 2 0xfcc3f00), c851t⟩
theorem c851tll_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tll.values = true := by
  decide +kernel
theorem c851tlr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tlr.values = true := by
  decide +kernel
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c851tll c851tlr (by decide +kernel) c851tll_closed c851tlr_closed
theorem c851trl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851trl.values = true := by
  decide +kernel
theorem c851trr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851trr.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c851trl c851trr (by decide +kernel) c851trl_closed c851trr_closed
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 25345837447
noncomputable def c852tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfc00f000fc03c3f0f30000000f0003f000ff00
noncomputable def c852tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc343c0dff034300d3fff0003103cc7f00d
noncomputable def c852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c852tll c852tlr
noncomputable def c852trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f0c833f20ffcbffcdfc337fccdfcf343032
noncomputable def c852trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc30ff0f3fcf33f000fcf03f3f0fcff3f
noncomputable def c852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c852trl c852trr
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c852t⟩
theorem c852tll_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tll.values = true := by
  decide +kernel
theorem c852tlr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tlr.values = true := by
  decide +kernel
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c852tll c852tlr (by decide +kernel) c852tll_closed c852tlr_closed
theorem c852trl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852trl.values = true := by
  decide +kernel
theorem c852trr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852trr.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c852trl c852trr (by decide +kernel) c852trl_closed c852trr_closed
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 25345837547
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7c3cfcf3cfcf3003c00003c00fc03fc0
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfccf23fc80f33f34c323034f0d3334f32
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 25416237207
noncomputable def c854tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x51f76150001761ca0400051e72810001765d8571198000420000000004000558000100c46600010200000002281
noncomputable def c854tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x311c0054d3d01714d5e2c711c53578b1017001534f405c51f78b1000a000a8b405c5d978b1c471765e2c711c51f78b1
noncomputable def c854tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87389717) c854tlll c854tllr
noncomputable def c854tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23888008a4d01714d5d91711c53576452e22002293405c51f7645c47004534f405c5d97645c471765d91711c51f7645
noncomputable def c854tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x238880089d2000a2a3f078002a28fc1e8e22000a748002beecc1ec47004523a4002800058a000acbb3078002eaecc1e
noncomputable def c854tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3374770899177) c854tlrl c854tlrr
noncomputable def c854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24697195837) c854tll c854tlr
noncomputable def c854trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2388a28fc5e2e222a3f17a3888a8fc5e2e228a3f178b88eaecc5e8e22cbb3178b88beecc5e8e22fbb317a388eaecc5e
noncomputable def c854trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c01147c70001abb0e0c0000a8f38300000151e5c00032ec3838e222a6b178b88a29ac5e8e228a6b1780003eec383
noncomputable def c854trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 792566803550) c854trll c854trlr
noncomputable def c854trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2388eaecbe38e22fbb2f8c002eaecbe32e23abb2f8c002beecbe3000acbb2f8cb88b2ecbe38e22cbb2f8cb88beecbe3
noncomputable def c854trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8e228a6af8c002a29abe32e228a6af8cb888a9abe32e228a3ef8e388a28fbe3000a2a6af8e3888a9abe3
noncomputable def c854trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707328995) c854trrl c854trrr
noncomputable def c854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3374771685319) c854trl c854trr
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 792609082462) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x8a6854d5357a3ef765c08a0054451e2a3f5763eec65d800200010000), (unpackWindows 6 3 5 0x311c00b88e225c440028000), c854t⟩
theorem c854tlll_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tlll.values = true := by
  decide +kernel
theorem c854tllr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tllr.values = true := by
  decide +kernel
theorem c854tll_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87389717) c854tlll c854tllr (by decide +kernel) c854tlll_closed c854tllr_closed
theorem c854tlrl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tlrl.values = true := by
  decide +kernel
theorem c854tlrr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tlrr.values = true := by
  decide +kernel
theorem c854tlr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3374770899177) c854tlrl c854tlrr (by decide +kernel) c854tlrl_closed c854tlrr_closed
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24697195837) c854tll c854tlr (by decide +kernel) c854tll_closed c854tlr_closed
theorem c854trll_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trll.values = true := by
  decide +kernel
theorem c854trlr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trlr.values = true := by
  decide +kernel
theorem c854trl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 792566803550) c854trll c854trlr (by decide +kernel) c854trll_closed c854trlr_closed
theorem c854trrl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trrl.values = true := by
  decide +kernel
theorem c854trrr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trrr.values = true := by
  decide +kernel
theorem c854trr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707328995) c854trrl c854trrr (by decide +kernel) c854trrl_closed c854trrr_closed
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3374771685319) c854trl c854trr (by decide +kernel) c854trl_closed c854trr_closed
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 792609082462) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 25448237207
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc343f13037c0df303fc00003c00fc00031
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f300fcc3f33f8ffeff34c323cc80f3
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 25451437207
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f8ffef0cbc3e33f8c0df0340310003c000fc4c32
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 25473837327
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc03f3cc8f0d30c83f200c430c3333f000003c00f300c0d
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 25473837347
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3c30ccc00c7cc00003c00fc00c0c
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fc803303ccf320c34f0d30c80f2
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 25473837387
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0fc8c323cc80f33034ccc00c7f000003c00f300f0d
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 25473837427
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d30cbffc00c4c0d33f3cfc0003c00f0f0ffc
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 25473837447
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c34ffc00c4c0df303fc00003c00fc00cfc
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f300fcc3f3cc83f2f337fcd30c80f3
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 25473837487
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c0d30c8ffc0003c0033f0031
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcc03ff0ffcff
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 25473837527
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff203cccf20cc4c0d30c83f2
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 25473837547
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f3c33f0ffcf303fc00003c00fc00c3c
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f20ccc0f330c8f323c340cd0f340f2
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 25473837587
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3ff0fc80f30fcc0313034cfc0003c003ff0c32
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 414677367
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c800e000c0310003c003030c3d
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 446677367
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c33f000003c000c03cc0
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03030c03e3cf4c323ccbc03
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 10625877387
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00c00f000c03230c8c0300f4c0c00c7c000000c000030c3d
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 23425877387
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f2f00c0310003c003030c3d
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 1665877547
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c4c31f0c4c3c0003000f003c3c
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303cc3203f4cfdf3f7c32
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 2945877547
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303c0fdc3f4c3200c70310003c0030f0c3d
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 11905877547
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc32000fc0300c4c3d0003c0030f00fd
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 14465877547
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f4c32f00c0310003c0030f0c3d
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 15745877547
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fcc3233f7cfdf0cbc3df0c4c3df0f0000f000c3c00c40fd
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 17025877547
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30c8cfdf3f7c32f0f403130f4c3c0003c00f0f00fd
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 18305877547
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f4c32f00c0310003c0030f0c3d
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 22145877547
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f4c32f00c0310003c0030f0c3d
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 24705877547
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf4c3c3cf0031fc03cc00003c000c03fc0
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc330fcf3ffc0fcc330c8f32f00c3c3
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 414677567
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30c303fc0c0ce30c8f32f00cc3d3cf0031f300000f003f0030f0f3d
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 446677567
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31ff00c3c3cf3f000003c000c03cc0
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0fcc30f0c0fe3cf4c323ccbc03
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 2945877587
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d0cf0f3c00c7cc000f03000003c00fc00c3c
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3033ff03030ccc3300fc033cf4c323cc8f03
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 10625877587
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130f4c3c0cf0f3cfc00cc00003c000c03cc0
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c3330fcc33ccbc033cf4c320ccbf03
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 15745877587
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc32f00c0310003c0030f0c3d
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 23425877587
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30c83f2f00cffc00c4c3c0003c0033f0c3d
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 533077387
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc033038c32003800330f403100f7c000000c000030032
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 533077547
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f4c3230380310003c0000f00f1
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 533077587
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf403130f433d3303cc00003c00fc0003c
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff03030ccc30c38f0e0cc8f32303bc03
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 8222677207
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ef00cc3d0003c0000c4c32
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 565077247
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc333cc0f033f0c03030c00003c00fc00cc0
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f7f31c3c403d0cc7331f330031c0c4f31
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f8cf2f3c803efcf4c320cf733d3cf4f32
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3fcf8c030cfb33e3cfbc03
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 565077447
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80310003c0003f0c3d
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 565077547
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbc0330c8c3e33f80310fc40fc0003c000ff0c3d
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 571477247
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c83032cc0c8303d300f7c03dcc0f400313c333f0ccfc03000003c000f00c0c333c031
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00fc0fecc00c00fe0c0fb303e303f8c03e3cfcbf3f20cfc8f0f2fc3c803f2ccfcbc03e
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 3134677207
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c833230f433d3cf7cc000c7f000003c00330003d
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cffc0c0c3330cc03f00c33e00f8c3e3cf8f03
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 8254677207
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ff03f30cf3e3cc8c3ef00cf3d00c4c3dfc00000f000300f300c32
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 15934677207
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ef00cc3d0003c0000c4c32
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 8257877367
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0300c8c32f00c03100f7c000000c000030c3d
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 10837077207
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00ef00cc3d0003c0000c4c32
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 21057877247
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0cc40331c0cc70031f03300031f00c400cc3c033f00cc030000003c00000c0f030300cc
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ff003f0c0fcf003fc3c83003000fc30f20c0cb30320c0f7f331000f7003dcc0f730f2
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 21057877447
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32f00c0310003c0003f0c3d
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 22337877207
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32f00cc3d0003c0000c40fd
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 23637077207
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffcc330ffc033cc80cefc0cf3d00c4c3dfc00000f000300f300c32
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 23646677207
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3d3cf7cc00003c00fc00031
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330fc3030338003f00ff03
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 23656277207
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3d0003c0000c4c32
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 23659477207
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f33fbc3e03fbcfef0cbc3d30c80310003c0030f4c3e
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 23662677207
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3d0003c0000c4c32
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 23672277207
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff3ff8cfe0ffbc0330c8c3d0ff40310003c000fc40fe
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 23678677207
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c3d3cf4c32f303fc00003c00fc00031
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0f0ffc330fff03000fc030c0fcc3
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 1038677267
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc733100c4cccf33303103330c0f033c000000c0003030cc
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33c03bcf2003803330cbc3dc0cb03dfcc403d30f4cf2
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 1032277367
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3bc3330c8c0e0c3b03103c4ccc0003c0000c4c3d
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 1064277367
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3133c7ccc0003c003330031
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccf3efcfbc3ef0f4c32f0c833e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 24065877387
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fccf303fc00003c00fc00c0c
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcc03f03cbc333cf4c323ccbf33
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 6145877547
noncomputable def c912tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc303c0c03c30300c000000f00000300c0c0
noncomputable def c912tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f3fcfcff033fcfc0f030fccc3f333fc
noncomputable def c912tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c912tlll c912tllr
noncomputable def c912tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc733313ccc7c33100cc7033130cc43331
noncomputable def c912tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f430fdcc3f4f33dcc0f4333dcccf7f33d
noncomputable def c912tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c912tlrl c912tlrr
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c912tll c912tlr
noncomputable def c912trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff70ffd33ff7c3fd00ff703fd30ff40ffd
noncomputable def c912trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cb30f23c3c83032cfff4fffdffff430f2
noncomputable def c912trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c912trll c912trlr
noncomputable def c912trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03f000f3003cf0f3c00cfc0333c0cff0f3
noncomputable def c912trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c912trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c912trrl c912trrr
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c912t⟩
theorem c912tlll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlll.values = true := by
  decide +kernel
theorem c912tllr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tllr.values = true := by
  decide +kernel
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c912tlll c912tllr (by decide +kernel) c912tlll_closed c912tllr_closed
theorem c912tlrl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlrl.values = true := by
  decide +kernel
theorem c912tlrr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlrr.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c912tlrl c912tlrr (by decide +kernel) c912tlrl_closed c912tlrr_closed
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trll.values = true := by
  decide +kernel
theorem c912trlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trlr.values = true := by
  decide +kernel
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c912trll c912trlr (by decide +kernel) c912trll_closed c912trlr_closed
theorem c912trrl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trrl.values = true := by
  decide +kernel
theorem c912trrr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trrr.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c912trrl c912trrr (by decide +kernel) c912trrl_closed c912trrr_closed
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 12545877547
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcff03c3cfcf00c00003c00fc03cc0
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3cf4cfd0ff43313ff3ffc00c4c3d
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c913tll c913tlr
noncomputable def c913trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffccfcf3ffcc0333cc8cf23fcbc33
noncomputable def c913trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913trl.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913trr.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 15105877547
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c4c3df0f4cfc0003c00f0f3cfc
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc320ff4ffdfff7c33
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 16385877547
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30c8ffdfff7c33f0f403130f4cfc0003c00f3f03fd
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 18945877547
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff30c8ffdfff7c33f0f403130f4cfc0003c00f3f03fd
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 22785877547
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff4c32f0cc0310003c0033f0c3d
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 25345877547
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43fd00c433130f4cfcf3f03c00003c00f0f3ffc
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f330c8cf23fcbc3f
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 3585877587
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf30cbc33303f03130f4cfc0003c0000c40fd
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 16385877587
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f7cfc0003c0033f0031
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc33f3f4c32f0cbc3f
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 24065877587
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc320fcbc333ff00310003c0033f0c3d
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 8769877387
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc32f0cc00f00c4c3d0003c003030cfd
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 8769877587
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4f3c00c4c3dfc03cc00003c000c00c3c
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0ffc3c0cff0cff333ff4c323ccbcf3
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 21569877287
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3033cc0c3303fc03ff00f0cc3cf0003c00cf0030c000000f0003c3000fc0
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff40ffd0c3f40f3d0fcf403fd00cf40f310c0f4ffcc03f303fcc000c4333d
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc00ff300fc3ff33ffcfc03f0cfcc30f33c3cc3ff20c0c833f23c0ccf3f3
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffccfff3cffc0ffff3ffcc3fff0ffcf0fff03fc30ff00ffc33ff
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 25416277207
noncomputable def c925tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ff1ffc703dc0c43f10003c0000c73f1
noncomputable def c925tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c925tll c925tlr
noncomputable def c925trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccc33f338fceff3bc33
noncomputable def c925trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c925trl c925trr
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tll_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tll.values = true := by
  decide +kernel
theorem c925tlr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tlr.values = true := by
  decide +kernel
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c925tll c925tlr (by decide +kernel) c925tll_closed c925tlr_closed
theorem c925trl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925trl.values = true := by
  decide +kernel
theorem c925trr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925trr.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c925trl c925trr (by decide +kernel) c925trl_closed c925trr_closed
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 25419477207
noncomputable def c926tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3fc7ff100f70310fc7c000000c0000c73f1
noncomputable def c926tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320038ffdfff4032f3f43fd03f70fd33f73fd
noncomputable def c926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c926tll c926tlr
noncomputable def c926trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3ff38c33f0cc3cecf38cce033b0cef338fce
noncomputable def c926trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffffccc3ff0fccff
noncomputable def c926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c926trl c926trr
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c926t⟩
theorem c926tll_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tll.values = true := by
  decide +kernel
theorem c926tlr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tlr.values = true := by
  decide +kernel
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c926tll c926tlr (by decide +kernel) c926tll_closed c926tlr_closed
theorem c926trl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926trl.values = true := by
  decide +kernel
theorem c926trr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926trr.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c926trl c926trr (by decide +kernel) c926trl_closed c926trr_closed
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 25448277207
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f7ffd0fc4c3d0003c0000c7c3d
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 25451477207
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32f0f8cfdf3f4c320fc4c3d0003c0000c7c3d
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f3f8ffefffbc3f
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 1173077247
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef0ccc3d30c8c0e0c300310003c0000300f1
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 1173077447
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c0003c0030f033c
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f038ccef338c32f3c4c3df0f7c32
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 1173077487
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf433c00c4c3dfc03cc00003c000c03fc0
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33f3bc333cc8cce0f3bf33
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 1173077547
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f433c00c40f1f303fc00003c00fc0003c
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33c38cce30c8f323038fce
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 1176277247
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303df00f4303d3fcc7f33103cc7ff31f00c7f0cc000c7f00c00000f0003c330f331
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f33c0cc30f3f0f3b30ce00f3b3033f033833f2fcfcb3032f0cf43032fc3c830ce
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 3742677207
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cc0e333bc3303c4c3d0003c0000c4c32
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 8862677207
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403130f7cc00003c00fc03fc0
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcf3ffcfc333cc8cce3f3bf33
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 10142677207
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403130f7cc00003c00fc03fc0
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcf3ffcfc333cc8cce3f3bf33
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 16542677207
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f3c4c3df0f7c310003c0000c4cf1
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffc33f038ccef338c3f
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 22942677207
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f130f4f3df303fc00003c00fc00031
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcc03f3f3bc333038f0e333bf33
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 1205077547
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3233f8ffe00c43f10003c000ff0c3d
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 3768277207
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f43fdffc703d30f43f1cfc40310003c00c0c4ff1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfe30cfc3303fb0fe3ff7ffd30c8cfe
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 5048277207
noncomputable def c941tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40310000c00f003031
noncomputable def c941tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f703d3fc7ff100f4c3d
noncomputable def c941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c941tll c941tlr
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333cc3333fbcfef0cc0fec0fbc3ec0cb3fd3ff7ffd30cb0fe
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c941t⟩
theorem c941tll_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tll.values = true := by
  decide +kernel
theorem c941tlr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tlr.values = true := by
  decide +kernel
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c941tll c941tlr (by decide +kernel) c941tll_closed c941tlr_closed
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 16568277207
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3f8c3233fbc333ff7c3d0ff40310003c0030f7ffd
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 17848277207
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff4c3d0003c0000c7c3d
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fccfe30cbc32f0fbcfe
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 3774677207
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf33fbc33303cc3d03f40310003c00c0c4c32
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 8894677207
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dff0003130f7f000003c000c03cc0
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcf3ffcfc333cc8cfe3ffbf33
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 16574677207
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c310003c0000c4c3d
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc33f0c8cfef3fbc3f
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 17854677207
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfef0ccc3d0003c0000c4c32
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 19134677207
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33fbc3d30c80310003c0030f7cfe
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 22974677207
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ffbc330fc4c3d0003c0000c4c32
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 5070677207
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383ce003803230cb00ec0f703100f7c000000c0000c4c3d
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f0cf003c0cf333c3f3cfcc0f330cfc33c3ccff3
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 8897877367
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3dff0030c00c4f00fc03c000000c000c03cc0
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cfff3033fc333cccf3200c8c3230cff33
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 8897877467
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333ccf230cbc32f3c8c3dfcf00310cf0000f003c3c3cf3c3d
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 10177877247
noncomputable def c953tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc7331f333fcc0003c00f030031
noncomputable def c953tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdccf4f3dfcf7c3d00f703d30f433d
noncomputable def c953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c953tll c953tlr
noncomputable def c953trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfc3333cfcf33fcbff230c8cf2f3c8c33
noncomputable def c953trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccf303c0cfc33fccf
noncomputable def c953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c953trl c953trr
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tll_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tll.values = true := by
  decide +kernel
theorem c953tlr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tlr.values = true := by
  decide +kernel
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c953tll c953tlr (by decide +kernel) c953tll_closed c953tlr_closed
theorem c953trl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953trl.values = true := by
  decide +kernel
theorem c953trr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953trr.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c953trl c953trr (by decide +kernel) c953trl_closed c953trr_closed
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 10177877447
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdfcf7cfd0cf4c3df0f4f3df0c7ffc00c7c3c0003c00f3f0331
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf3fcccf3f3ccff2f0c8cf2f0cfff3
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 11464277207
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccccf303830ecc380f130f40310003c00c0c4c32
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 11477077207
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403130f7cc00003c00fc03fc0
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333ff333cc830ef0cfcf3
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 11480277207
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403130f7cc00003c00fc03fc0
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333ff333cc830ef0cfcf3
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 11496277207
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf130f7c310003c0000c4cf1
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cf3ef0cbc3e0cfbf3e
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 17870677207
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf338c32f038ccec0c4c3d0003c0000c7c3d
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc0fccfff0cccf3f3cfcff
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 21697877247
noncomputable def c960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc3f33ccc03330cc0f30fc0ff003c00003c00cf03c0c
noncomputable def c960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dc0f4c3df0f4f31fcc433100c7031ccc403d
noncomputable def c960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c960tll c960tlr
noncomputable def c960trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f3c8ff2ffcb3fd30cb0fdfcf40fd0ff4cf2
noncomputable def c960trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3ffff3f3ccff330fccff
noncomputable def c960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c960trl c960trr
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c960t⟩
theorem c960tll_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tll.values = true := by
  decide +kernel
theorem c960tlr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tlr.values = true := by
  decide +kernel
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c960tll c960tlr (by decide +kernel) c960tll_closed c960tlr_closed
theorem c960trl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960trl.values = true := by
  decide +kernel
theorem c960trr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960trr.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c960trl c960trr (by decide +kernel) c960trl_closed c960trr_closed
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 21697877447
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff3cfc0003c0033f03fc
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc32f0f4cfdf3f7c33
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 22977877207
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0ccc3d0003c0000c43fd
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 24277077207
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dff0003130f7f000003c000c03cc0
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333fff333cc83cef0cfcf3
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 24286677207
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c3d3cf4c32f303fc00003c00fc00031
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcfff333fc0f3f0cc333fccfcf3
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 24296277207
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f4c3d0003c0000c7c3d
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 24299477207
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcffef3f83fefffbc3e30cbc3230f4000f000031f0f4cfe
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 24302677207
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0ccc3d0003c0000c4c32
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 24312277207
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe33f83fef0ccc3d0ff40310003c000fc4c32
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 24318677207
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ffbc330fccc3d0003c0000c4c32
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 1893247
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c400ccf03300031f0300f00c00000f00000303f00c
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c83032cc0c830f2c00f4303d3ccc7f331000f7303d
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 78693267
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3200380310003c000330c3d
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 142693267
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3200380310003c000330c3d
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 206693267
noncomputable def c973tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf030f0c3303cc03033f000303c000000c003c030c0
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3100f4331ccc4f31f33003103330cc3333031
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c973tll c973tlr
noncomputable def c973trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8032c0c8c32ccf4f3d30f7c3d0cf7f3d
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030c30ecc38003f3c800e03cb0f233cb00e
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c973t⟩
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tll.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973trl.values = true := by
  decide +kernel
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 270693267
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3200380310003c000330c3d
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 398693267
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3200380310003c000330c3d
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 462693267
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3200380310003c000330c3d
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 526693267
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0330c03303cc03c03f000000c00f0000c0
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc73313333cccfc300ccc330031
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320ccbf3d00cb0320cf733dc0f4c3df0f4f3d
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030c30ecc38003f3c800e3ccb0f233cb00e
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 590693267
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3200380310003c000330c3d
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 718693267
noncomputable def c979tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0330c03303cc03c03f000000c00f0000c0
noncomputable def c979tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73313333cccfc300ccc330031
noncomputable def c979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c979tll c979tlr
noncomputable def c979trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc8f3dfcf7032f0f433d00f703d30f733d
noncomputable def c979trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf30e00cc333003b00ec3c8cf2f3c830e
noncomputable def c979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c979trl c979trr
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c979t⟩
theorem c979tll_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tll.values = true := by
  decide +kernel
theorem c979tlr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tlr.values = true := by
  decide +kernel
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c979tll c979tlr (by decide +kernel) c979tll_closed c979tlr_closed
theorem c979trl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979trl.values = true := by
  decide +kernel
theorem c979trr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979trr.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c979trl c979trr (by decide +kernel) c979trl_closed c979trr_closed
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 782693267
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00ec038c3230f7c3df0cb031f330031c330000f0000cc3330c31
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 846693267
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3200380310003c000330c3d
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 910693267
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330cc00ef0f4c32c03b031f330031c330000f0000cc3330c3d
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 1038693267
noncomputable def c983tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0c3300f0c00c30330c0fc30300c030300f00000003300000303c0c0
noncomputable def c983tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c033f00c30f03c3c0cc033fcc000f033cc0f33003cc03f30303c0
noncomputable def c983tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c983tlll c983tllr
noncomputable def c983tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33333ccccfc3300cccc3330c0ccf033000cc3cc33f30cc0330f0cc
noncomputable def c983tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc4f33130cc7c3310ccc7003100cc7fccccf330fccc000c70331
noncomputable def c983tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c983tlrl c983tlrr
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c983tll c983tlr
noncomputable def c983trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303d00cf7c03dffcc4c03d0c0f43f31cfcc4cf3103cc70f31f3cc4ff31
noncomputable def c983trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c830f2f00c83032303c8f33dfccf4333d30cf7c33dcccf4c032
noncomputable def c983trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c983trll c983trlr
noncomputable def c983trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcbf3f2ff3c833f2ccfc83cf2cf3c8ccf23c3cbf0f2f33c8fcf2
noncomputable def c983trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf0cf3c00cc00f3c03ccc30ef0c38030ec003bc00ec0c380033
noncomputable def c983trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c983trrl c983trrr
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c983t⟩
theorem c983tlll_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tlll.values = true := by
  decide +kernel
theorem c983tllr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tllr.values = true := by
  decide +kernel
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c983tlll c983tllr (by decide +kernel) c983tlll_closed c983tllr_closed
theorem c983tlrl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tlrl.values = true := by
  decide +kernel
theorem c983tlrr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tlrr.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c983tlrl c983tlrr (by decide +kernel) c983tlrl_closed c983tlrr_closed
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trll_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trll.values = true := by
  decide +kernel
theorem c983trlr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trlr.values = true := by
  decide +kernel
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c983trll c983trlr (by decide +kernel) c983trll_closed c983trlr_closed
theorem c983trrl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trrl.values = true := by
  decide +kernel
theorem c983trrr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trrr.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c983trrl c983trrr (by decide +kernel) c983trrl_closed c983trrr_closed
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 1102693267
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1c330ccc0003c000333ccc
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0ef03803330c800ef3c4c3df0f700e
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 1166693267
noncomputable def c985tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf030f0c3303cc03033f000303c000000c003c030c0
noncomputable def c985tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3100f4331ccc4f31f33003103330cc3333031
noncomputable def c985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c985tll c985tlr
noncomputable def c985trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3203cb03230cb332ccf4f3d30f7c3d0cf7f3d
noncomputable def c985trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cc30ecc38033cfc800e33cbcf20fcb00e
noncomputable def c985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c985trl c985trr
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tll_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tll.values = true := by
  decide +kernel
theorem c985tlr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tlr.values = true := by
  decide +kernel
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c985tll c985tlr (by decide +kernel) c985tll_closed c985tlr_closed
theorem c985trl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985trl.values = true := by
  decide +kernel
theorem c985trr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985trr.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c985trl c985trr (by decide +kernel) c985trl_closed c985trr_closed
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 1230693267
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e00cc0f300c4c3d0003c000330c32
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 158693267
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3200380310003c000330c3d
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 286693267
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3200380310003c000330c3d
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 542693267
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x62a22810152a96215000000022814c136aaad20054aad55404c12000ad200548a58854000f554b0c00005555714000e014b0c00004b1510000000000400054800010000000155c500548ad5540
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x555263b2a615549388000005263b001d6aaa558002cb1548a001c000a558a9800524e20000a930e08a985556aa500002930e08002daaaaa50000a962a740028002aa52a60015aa94002800048a
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10848925) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x54b02962aab0056962aab5456ad55200a56aa80010000), (unpackWindows 4 3 5 0x2a6002a40028000), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10848925) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 606693267
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3200380310003c000330c3d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 798693267
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4ccc0003c000333ccc
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cc00ef0f4c32f0cb00e
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 926693267
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33c038c32003803330f7ccc00c40cc0003c003333c3d
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
