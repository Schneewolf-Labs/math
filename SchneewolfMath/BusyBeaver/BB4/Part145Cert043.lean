import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3447M : Machine 4 := unpackMachine4 876236477
noncomputable def c3447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03200f3703cd003c70fccf3f3300f13c33300ccf0330300c000c030f0003300fcc
noncomputable def c3447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ccfcf33c0ff830fe00ff80f33f00f8003ec00f833f2cc0cbf032ccfc8f03e
noncomputable def c3447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c3447tl c3447tr
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c3447t⟩
theorem c3447tl_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447tl.values = true := by
  decide +kernel
theorem c3447tr_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447tr.values = true := by
  decide +kernel
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c3447tl c3447tr (by decide +kernel) c3447tl_closed c3447tr_closed
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 885836477
noncomputable def c3448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c3448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c3f83fecffb03ec0c8cf23fc80fe
noncomputable def c3448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3448tl c3448tr
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3448t⟩
theorem c3448tl_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tl.values = true := by
  decide +kernel
theorem c3448tr_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tr.values = true := by
  decide +kernel
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3448tl c3448tr (by decide +kernel) c3448tl_closed c3448tr_closed
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 892236477
noncomputable def c3449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34fcc03c43f13030ccc00c0cf00fc03cc
noncomputable def c3449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c3f83fecffb03e33c83f23fc80fe
noncomputable def c3449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3449tl c3449tr
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3449t⟩
theorem c3449tl_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449tl.values = true := by
  decide +kernel
theorem c3449tr_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449tr.values = true := by
  decide +kernel
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3449tl c3449tr (by decide +kernel) c3449tl_closed c3449tr_closed
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 3458636477
noncomputable def c3450t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cf3c0cff03303ccfc00d00f34300c000c030f0003c4c032
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3450t⟩
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450t.values = true := by
  decide +kernel
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 6018636477
noncomputable def c3451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcd30300f100c0cf0f3c30f1
noncomputable def c3451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf33fccc0f3f0cc33300cf03330cf333
noncomputable def c3451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3451tll c3451tlr
noncomputable def c3451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f00f303fc0f3fcfff3f3cc3f3cfcc00f
noncomputable def c3451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf3c3ff0f033fccf
noncomputable def c3451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c3451trl c3451trr
noncomputable def c3451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3451tl c3451tr
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3451t⟩
theorem c3451tll_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tll.values = true := by
  decide +kernel
theorem c3451tlr_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tlr.values = true := by
  decide +kernel
theorem c3451tl_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3451tll c3451tlr (by decide +kernel) c3451tll_closed c3451tlr_closed
theorem c3451trl_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451trl.values = true := by
  decide +kernel
theorem c3451trr_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451trr.values = true := by
  decide +kernel
theorem c3451tr_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c3451trl c3451trr (by decide +kernel) c3451trl_closed c3451trr_closed
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3451tl c3451tr (by decide +kernel) c3451tl_closed c3451tr_closed
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 8578636477
noncomputable def c3452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33ccf3cfc83333fcf03203c43cd303003033c0ff03c330f2
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3452t⟩
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452t.values = true := by
  decide +kernel
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 9858636477
noncomputable def c3453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cd00c40f13034ff03030f3000c0c3033c0f0c
noncomputable def c3453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf003fc0ffc3c33333cf0f2c0cb332cfc8ff3
noncomputable def c3453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3453tl c3453tr
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3453t⟩
theorem c3453tl_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tl.values = true := by
  decide +kernel
theorem c3453tr_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tr.values = true := by
  decide +kernel
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3453tl c3453tr (by decide +kernel) c3453tl_closed c3453tr_closed
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 12418636477
noncomputable def c3454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f2cfcb0323f37fcdccc80f13030f0c3fc003033c3cf0ffc03cd
noncomputable def c3454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30f303fc0f3c3fff3f3ccff3fccfc330cccf3333cc00f
noncomputable def c3454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c3454tl c3454tr
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3454t⟩
theorem c3454tl_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tl.values = true := by
  decide +kernel
theorem c3454tr_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tr.values = true := by
  decide +kernel
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c3454tl c3454tr (by decide +kernel) c3454tl_closed c3454tr_closed
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
noncomputable def c3455M : Machine 4 := unpackMachine4 18818636477
noncomputable def c3455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccfcdff3703230300f100c0cf0f3c03cd
noncomputable def c3455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcffffcfc3f33cfcf33fcc33f
noncomputable def c3455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c3455tl c3455tr
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3455t⟩
theorem c3455tl_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tl.values = true := by
  decide +kernel
theorem c3455tr_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tr.values = true := by
  decide +kernel
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c3455tl c3455tr (by decide +kernel) c3455tl_closed c3455tr_closed
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 22658636477
noncomputable def c3456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccd0f34fcd3030f0c00c0cf03fc00f1
noncomputable def c3456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff33ccff3c3cb3f20ccfc3f
noncomputable def c3456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3456tl c3456tr
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3456t⟩
theorem c3456tl_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456tl.values = true := by
  decide +kernel
theorem c3456tr_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456tr.values = true := by
  decide +kernel
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3456tl c3456tr (by decide +kernel) c3456tl_closed c3456tr_closed
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 25218636477
noncomputable def c3457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3fcfc3ff3fccf3c0c833303c403033c0c0c0f343f3
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3457t⟩
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  decide +kernel
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 1029836477
noncomputable def c3458tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x94bc03bef4012f00efbd054bc03bef43aae800753c2aba001dea3aae80077a82abc03bef43aa60000c1c000afa254300003e91914000a00014300000000180eab400006000003e89180eaba000143000280077a8
noncomputable def c3458tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3be85400000032810001448ca055293e91974eaa4fa465d01293e9197494a4fa465d00093e919745754fa465d25d53e91974ea98001df8012e80ef55c54ba03bd57252e80ef55c0154fa465d0aa93e91974
noncomputable def c3458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734037734748) c3458tll c3458tlr
noncomputable def c3458trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x53300000e08055000038257540000e095291df7ef9eaa477dfbe41291df7ef994a477dfbe40091df7ef9975403be9d40551df7ef9015403be9d65d500efeb15754000fba65d50003ee9575403be9d4aa91df7ef9
noncomputable def c3458trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x94ba77d22ac12e9df48ab54ba77d22acaae9df48ab000077d120c0029df48abeaba77d22ad5291df4f46eaa477d3d181291df4f46002477d3d180551df4f265754001d8fa5d5000763e2aa477d3d1a5291df4f46
noncomputable def c3458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500285766942) c3458trl c3458trr
noncomputable def c3458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500286746289) c3458tl c3458tr
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df401defa240038000), (unpackWindows 17 3 5 0x4a5d54ba0977aae955d94a4a94812975522aa4004baa64baa575402a80028000), c3458t⟩
theorem c3458tll_closed : every (GhostNGram.checkLocal c3458M c3458S 2) c3458tll.values = true := by
  decide +kernel
theorem c3458tlr_closed : every (GhostNGram.checkLocal c3458M c3458S 2) c3458tlr.values = true := by
  decide +kernel
theorem c3458tl_closed : every (GhostNGram.checkLocal c3458M c3458S 2) c3458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734037734748) c3458tll c3458tlr (by decide +kernel) c3458tll_closed c3458tlr_closed
theorem c3458trl_closed : every (GhostNGram.checkLocal c3458M c3458S 2) c3458trl.values = true := by
  decide +kernel
theorem c3458trr_closed : every (GhostNGram.checkLocal c3458M c3458S 2) c3458trr.values = true := by
  decide +kernel
theorem c3458tr_closed : every (GhostNGram.checkLocal c3458M c3458S 2) c3458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500285766942) c3458trl c3458trr (by decide +kernel) c3458trl_closed c3458trr_closed
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 2) c3458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500286746289) c3458tl c3458tr (by decide +kernel) c3458tl_closed c3458tr_closed
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 1033036477
noncomputable def c3459tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5d56a855a2d755aa000280076a855a2001daa15688dd56a8000a0001431568800050c0000000060152280001800000d724600002b5c950c
noncomputable def c3459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aac03b62e400000ed7150000eab5c562ab00038b90000000ca04000392328155a237554d1568b5d55348aa40000a062a90003715
noncomputable def c3459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471160546612) c3459tll c3459tlr
noncomputable def c3459trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15476bac980550000382b4540000e0ad15000091e8aac03b5d14aab3aad7452aaceab62e62ab3aad8b92aac03b5d162ab3aad745
noncomputable def c3459trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb45556bab6c0551daeadbb45476bab6c05555aeadb000076b920c00055ae483b45401bad5ad151daeb56b45556bad5ad15006eacb
noncomputable def c3459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906858278) c3459trl c3459trr
noncomputable def c3459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382365644985) c3459tl c3459tr
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd7546ead5ae3b5c01b9d5680ed6b92001c0018000), (unpackWindows 8 3 5 0x8aac555a2a92ad1b45402a80028000), c3459t⟩
theorem c3459tll_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459tll.values = true := by
  decide +kernel
theorem c3459tlr_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459tlr.values = true := by
  decide +kernel
theorem c3459tl_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471160546612) c3459tll c3459tlr (by decide +kernel) c3459tll_closed c3459tlr_closed
theorem c3459trl_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459trl.values = true := by
  decide +kernel
theorem c3459trr_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459trr.values = true := by
  decide +kernel
theorem c3459tr_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906858278) c3459trl c3459trr (by decide +kernel) c3459trl_closed c3459trr_closed
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 2) c3459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382365644985) c3459tl c3459tr (by decide +kernel) c3459tl_closed c3459tr_closed
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 1036236477
noncomputable def c3460tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5598001f3623150007cd8dc54001f362db50007cd8000af92543000280077a8000000006000003e49180000a0001430b150007cd8
noncomputable def c3460tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef915015477d73c000000032810001248ca0556d80075648c62001d5937188007564b6e2001d5900589df5564
noncomputable def c3460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762490942820) c3460tll c3460tlr
noncomputable def c3460trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdaac0000e0a2ab00f9db101540000e0a2ab0000382b6e203e62a556d80f98a92c6203e62a631880f98a9dc6203e62a4002beb98a9
noncomputable def c3460trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1df24838aac001d8f8aae00efaca2c5403bed595660000b1e8c540002c7b7150000b1eb6d40002c780551df2e26
noncomputable def c3460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3078149374850) c3460trl c3460trr
noncomputable def c3460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23757559977) c3460tl c3460tr
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xefa9df201def9240038000), (unpackWindows 15 3 5 0xab6e2ab5b71dc6318c4b1880b155996dab715462a2c5402a80028000), c3460t⟩
theorem c3460tll_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tll.values = true := by
  decide +kernel
theorem c3460tlr_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tlr.values = true := by
  decide +kernel
theorem c3460tl_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762490942820) c3460tll c3460tlr (by decide +kernel) c3460tll_closed c3460tlr_closed
theorem c3460trl_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460trl.values = true := by
  decide +kernel
theorem c3460trr_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460trr.values = true := by
  decide +kernel
theorem c3460tr_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3078149374850) c3460trl c3460trr (by decide +kernel) c3460trl_closed c3460trr_closed
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23757559977) c3460tl c3460tr (by decide +kernel) c3460tl_closed c3460tr_closed
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 1045836477
noncomputable def c3461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc03c4c0c3c30ccc03c0cf000c0c303cc0ff0
noncomputable def c3461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce0ccf00ecc3b0cecccb0f203343cdc0cb3f2
noncomputable def c3461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3461tl c3461tr
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3461t⟩
theorem c3461tl_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tl.values = true := by
  decide +kernel
theorem c3461tr_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tr.values = true := by
  decide +kernel
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3461tl c3461tr (by decide +kernel) c3461tl_closed c3461tr_closed
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 1052236477
noncomputable def c3462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd00c80f13330fcc0fc4c0c3c30cf000c00f03fc00cc
noncomputable def c3462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf383330c3b30ec33b3f20038f3230cb332c3cb00e
noncomputable def c3462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3462tl c3462tr
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3462t⟩
theorem c3462tl_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462tl.values = true := by
  decide +kernel
theorem c3462tr_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462tr.values = true := by
  decide +kernel
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3462tl c3462tr (by decide +kernel) c3462tl_closed c3462tr_closed
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 1055436477
noncomputable def c3463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdc0c80f13330fcc0fc4c0c3c30cf000c00f03fc00cc
noncomputable def c3463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33cf3803330cc30ecc3800ec3cb3f2c03b0ce
noncomputable def c3463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3463tl c3463tr
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3463t⟩
theorem c3463tl_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tl.values = true := by
  decide +kernel
theorem c3463tr_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tr.values = true := by
  decide +kernel
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3463tl c3463tr (by decide +kernel) c3463tl_closed c3463tr_closed
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 1061836477
noncomputable def c3464tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc0c3300ccccffc333f00ffc0300ccf3c00cf00f3c030f0000c33030cc3c033f0
noncomputable def c3464tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f330cccc0f3303cf8033e30cf8cf3e300c80fcd33f3403cd00fc4c0cd30f34c03e
noncomputable def c3464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3464tl c3464tr
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3464t⟩
theorem c3464tl_closed : every (GhostNGram.checkLocal c3464M c3464S 2) c3464tl.values = true := by
  decide +kernel
theorem c3464tr_closed : every (GhostNGram.checkLocal c3464M c3464S 2) c3464tr.values = true := by
  decide +kernel
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 2) c3464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3464tl c3464tr (by decide +kernel) c3464tl_closed c3464tr_closed
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 1068236477
noncomputable def c3465tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4123281000003be0540551df3b646dac001ed52d6b0007b540000000ca0400280077a8b55a001ed50002800050c000000006000003e09180000af825432adb0007b54
noncomputable def c3465tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aac03beb380001df0483015477c329956a80076be2ab203be70aadb0000a9e6dac0002a7ad6a8000382ab6a0000e09b6a8000382b55a0002a7ad6b0000a9e
noncomputable def c3465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c3465tl c3465tr
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df001def8240038000), (unpackWindows 9 3 5 0x5ad66dad56d8aab2ad5b55a02a80028000), c3465t⟩
theorem c3465tl_closed : every (GhostNGram.checkLocal c3465M c3465S 2) c3465tl.values = true := by
  decide +kernel
theorem c3465tr_closed : every (GhostNGram.checkLocal c3465M c3465S 2) c3465tr.values = true := by
  decide +kernel
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 2) c3465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c3465tl c3465tr (by decide +kernel) c3465tl_closed c3465tr_closed
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 1077836477
noncomputable def c3466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c3466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ccfb0fecffb3f2c0cb332c3cb03e
noncomputable def c3466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3466tl c3466tr
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3466t⟩
theorem c3466tl_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tl.values = true := by
  decide +kernel
theorem c3466tr_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tr.values = true := by
  decide +kernel
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3466tl c3466tr (by decide +kernel) c3466tl_closed c3466tr_closed
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 1084236477
noncomputable def c3467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10f34fcc33303cc03c4ff03030cf000c00f00fc0f0c
noncomputable def c3467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0ccf0feccf80fe0ffb3f23fc8cf2cccb0f20fcb03e
noncomputable def c3467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3467tl c3467tr
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3467t⟩
theorem c3467tl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tl.values = true := by
  decide +kernel
theorem c3467tr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tr.values = true := by
  decide +kernel
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3467tl c3467tr (by decide +kernel) c3467tl_closed c3467tr_closed
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 1087436477
noncomputable def c3468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10f34fcc33303cc03c4ff03030cf000c00f00fc0f0c
noncomputable def c3468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcc3330ffb3fe33cf33e03fb3f2cccb0f2c0fb0fe
noncomputable def c3468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3468tl c3468tr
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3468t⟩
theorem c3468tl_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tl.values = true := by
  decide +kernel
theorem c3468tr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tr.values = true := by
  decide +kernel
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3468tl c3468tr (by decide +kernel) c3468tl_closed c3468tr_closed
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 1090636477
noncomputable def c3469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8333c0cb332c3c8f0c03c4ff000c0cf030303cd
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3469t⟩
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  decide +kernel
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 1157836477
noncomputable def c3470tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcaad07edaa0aab41fb6a8b2ad07edaa32ac80076a82ab2001daa2cac80076a8000b07edaa0aab6db0e24000b049d430aab1db0e24000a00014300000000180b2ac00006000004127180b2b2000143000280076a8
noncomputable def c3470tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2cacc1fb534caad07ed4d0aacc1fb534b2b3b6d54d000cedb55342ab3b6d54d32acedb5534b2b276d54d000c9db55342ab276d54d32acc1fb6a82ab307edaa2cacc1fb6a8caac001d4d32ac9db5534
noncomputable def c3470tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3424630440) c3470tlll c3470tllr
noncomputable def c3470tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcaa476d5bc0aa91db56f0b2a476d5bc32ab6db0e3ccaa5b6c38f2cab6db0e3c002476d5bc0aa96db0e3ccaac76c38f00096db0e3ccaa476c38f00091db0e3c2aa476c38f2ca91db0e3cb2ac76c38f2ca96db0e3c
noncomputable def c3470tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5536adcc90000fdb605400036adcc90000938ca072ab6db56f00000000ca0400000ed8152aadb6d5bc2ca96db56f0caa5b6d5bc00096db56f0b2ac76d5bc32ab1db56f02aa5b6d5bc2cab6db56f0
noncomputable def c3470tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733128382192) c3470tlrl c3470tlrr
noncomputable def c3470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482348139828) c3470tll c3470tlr
noncomputable def c3470trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfdb619419500ed865565403b619405500ed8650654fdb73655953f6dcd9559403b61940553f6dcd90654dab736559536adcd90154dab736419536adcc95654dab73255650003cd95594dab73655653f6dcd9
noncomputable def c3470trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x156e3f6dac204b8fdb6b0952e3f6dac254b803b6b080553609b1e04b803b6b0956e00edac20000d83e45959500003820000d824e095953f6d8655594fdb61941953f6d86501540000e095650000b1e
noncomputable def c3470trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22883522661) c3470trll c3470trlr
noncomputable def c3470trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1b6c120d595360fb6e000076c120d595360f9665594d83e598195360f9665594d83edb8000360f9660654d83f769595360fdda0154d83f76959500edb560654fdb6d595953f6db565594d83f768055360f966
noncomputable def c3470trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32acedb07ab2ab3b6c1eaecacedb07abcaadb6c1eacaab6db07abb2adb6c1eac00cedb07abcab276c1eacaac9db07abb2b276c1eaf2ab1db07ab2aac76c1eaecab1db07ab003276c1eac002edb07ab
noncomputable def c3470trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702220203) c3470trrl c3470trrr
noncomputable def c3470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108717333334) c3470trl c3470trr
noncomputable def c3470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470278327497) c3470tl c3470tr
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x83f7b6d4edaedb03b60d83dfb680ed6c13049c0038000), (unpackWindows 17 3 5 0x6559b2b2556400ce556b2ac555b2a959522aa40049595032a559402a80028000), c3470t⟩
theorem c3470tlll_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470tlll.values = true := by
  decide +kernel
theorem c3470tllr_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470tllr.values = true := by
  decide +kernel
theorem c3470tll_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3424630440) c3470tlll c3470tllr (by decide +kernel) c3470tlll_closed c3470tllr_closed
theorem c3470tlrl_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470tlrl.values = true := by
  decide +kernel
theorem c3470tlrr_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470tlrr.values = true := by
  decide +kernel
theorem c3470tlr_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733128382192) c3470tlrl c3470tlrr (by decide +kernel) c3470tlrl_closed c3470tlrr_closed
theorem c3470tl_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482348139828) c3470tll c3470tlr (by decide +kernel) c3470tll_closed c3470tlr_closed
theorem c3470trll_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470trll.values = true := by
  decide +kernel
theorem c3470trlr_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470trlr.values = true := by
  decide +kernel
theorem c3470trl_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22883522661) c3470trll c3470trlr (by decide +kernel) c3470trll_closed c3470trlr_closed
theorem c3470trrl_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470trrl.values = true := by
  decide +kernel
theorem c3470trrr_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470trrr.values = true := by
  decide +kernel
theorem c3470trr_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702220203) c3470trrl c3470trrr (by decide +kernel) c3470trrl_closed c3470trrr_closed
theorem c3470tr_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108717333334) c3470trl c3470trr (by decide +kernel) c3470trl_closed c3470trr_closed
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 2) c3470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470278327497) c3470tl c3470tr (by decide +kernel) c3470tl_closed c3470tr_closed
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 1161036477
noncomputable def c3471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c370c0d03c37000d03fc4000d0303433cc0f03003cc00fc000300c3c03cf00c03000f1
noncomputable def c3471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33030cccc33000cc0cce33338c0330033830f2033c8cf32300c8cc32003c8c0ce
noncomputable def c3471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c3471tl c3471tr
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c3471t⟩
theorem c3471tl_closed : every (GhostNGram.checkLocal c3471M c3471S 2) c3471tl.values = true := by
  decide +kernel
theorem c3471tr_closed : every (GhostNGram.checkLocal c3471M c3471S 2) c3471tr.values = true := by
  decide +kernel
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 2) c3471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c3471tl c3471tr (by decide +kernel) c3471tl_closed c3471tr_closed
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 1164236477
noncomputable def c3472tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c62001d593718800756456d4001f362db50007cd85598001f36000280077a88c54001f360002800050c000000006000004927180000b249d4337150007cd8
noncomputable def c3472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x231880f98a9dc6203e62a400000032810000938ca0400000ef915dab677d5590aab1df5cf0b6e2001d59156d80075642ab677d55936ab1df5cf0
noncomputable def c3472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1492635383140) c3472tll c3472tlr
noncomputable def c3472trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8aac0000e0b6ab000038256d4fae7766db53eb9dd901540000e08aab00f9db1daac03e76c76ad80f98a9b6e203e62a4aad80f98a955b603e62a40553eb9dd9
noncomputable def c3472trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15b500efb56000077c920caab1df2e26daac001d8f956e00efacab6d40002c795660000b1e0000f924e0a3150000b1edc540002c780553e49b1e
noncomputable def c3472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3078149374850) c3472trl c3472trr
noncomputable def c3472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1492636375209) c3472tl c3472tr
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x77d4ef900ef7c93249c0038000), (unpackWindows 17 3 5 0x2adbdab6556f6ab1556b6e2adc7718c63155996da95b56e2a8c5402a80028000), c3472t⟩
theorem c3472tll_closed : every (GhostNGram.checkLocal c3472M c3472S 2) c3472tll.values = true := by
  decide +kernel
theorem c3472tlr_closed : every (GhostNGram.checkLocal c3472M c3472S 2) c3472tlr.values = true := by
  decide +kernel
theorem c3472tl_closed : every (GhostNGram.checkLocal c3472M c3472S 2) c3472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1492635383140) c3472tll c3472tlr (by decide +kernel) c3472tll_closed c3472tlr_closed
theorem c3472trl_closed : every (GhostNGram.checkLocal c3472M c3472S 2) c3472trl.values = true := by
  decide +kernel
theorem c3472trr_closed : every (GhostNGram.checkLocal c3472M c3472S 2) c3472trr.values = true := by
  decide +kernel
theorem c3472tr_closed : every (GhostNGram.checkLocal c3472M c3472S 2) c3472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3078149374850) c3472trl c3472trr (by decide +kernel) c3472trl_closed c3472trr_closed
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 2) c3472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1492636375209) c3472tl c3472tr (by decide +kernel) c3472tl_closed c3472tr_closed
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 1173836477
noncomputable def c3473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13c30ccc3f303f03fc0f3000c0c3033c0c0c
noncomputable def c3473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce0ccf00ecc3b0ce03cb0f20f37032cccb3f2
noncomputable def c3473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3473tl c3473tr
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3473t⟩
theorem c3473tl_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473tl.values = true := by
  decide +kernel
theorem c3473tr_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473tr.values = true := by
  decide +kernel
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3473tl c3473tr (by decide +kernel) c3473tl_closed c3473tr_closed
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 1180236477
noncomputable def c3474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3403203c4ccc3f303f13c30ff03030cf000c00f00fc00cc
noncomputable def c3474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0ccf30ec03830ec33b0f2cfc8f3230cb33203c800e
noncomputable def c3474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3474tl c3474tr
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3474t⟩
theorem c3474tl_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tl.values = true := by
  decide +kernel
theorem c3474tr_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tr.values = true := by
  decide +kernel
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3474tl c3474tr (by decide +kernel) c3474tl_closed c3474tr_closed
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 1183436477
noncomputable def c3475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c3475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccf0cecf38c33c03b30e03cb0f2cfc80ce
noncomputable def c3475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3475tl c3475tr
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3475t⟩
theorem c3475tl_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tl.values = true := by
  decide +kernel
theorem c3475tr_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tr.values = true := by
  decide +kernel
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3475tl c3475tr (by decide +kernel) c3475tl_closed c3475tr_closed
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 1189836477
noncomputable def c3476tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033300cccfc03ff0cffc33cf000fc030f0000c33030cc3c033f0
noncomputable def c3476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc733cc0ff333fcccc3333cccccc303f0ccfc3033cc
noncomputable def c3476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c3476tll c3476tlr
noncomputable def c3476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff2300f80cf2333c8c3f233f34c03200f34c3cd03f34c0f2
noncomputable def c3476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33cfccc3333ccccc0f33333f8c3fe33cf8c0fe033f8cffe
noncomputable def c3476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c3476trl c3476trr
noncomputable def c3476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3476tl c3476tr
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c3476t⟩
theorem c3476tll_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tll.values = true := by
  decide +kernel
theorem c3476tlr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tlr.values = true := by
  decide +kernel
theorem c3476tl_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c3476tll c3476tlr (by decide +kernel) c3476tll_closed c3476tlr_closed
theorem c3476trl_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476trl.values = true := by
  decide +kernel
theorem c3476trr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476trr.values = true := by
  decide +kernel
theorem c3476tr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c3476trl c3476trr (by decide +kernel) c3476trl_closed c3476trr_closed
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3476tl c3476tr (by decide +kernel) c3476tl_closed c3476tr_closed
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 1196236477
noncomputable def c3477tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3be05405500003820000000ca06d6b0007b542aaa77ced9000024e3281ab6c001ed5000280077a8b55a001ed50002800050c000000006000004127180000b049d431b6b0007b54
noncomputable def c3477tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x155b00eface000077c120eb6a80076be0154f826a78aaa9df0ca6557203be70aadb0000a9e6dac0002a780003e093826daa0000e0ad6a8000382b55a0002a7ad6b0000a9e
noncomputable def c3477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944871170946) c3477tl c3477tr
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xef800ef7c13049c0038000), (unpackWindows 10 3 5 0x2d6b36d6556d56dab6a9555b55a02a80028000), c3477t⟩
theorem c3477tl_closed : every (GhostNGram.checkLocal c3477M c3477S 2) c3477tl.values = true := by
  decide +kernel
theorem c3477tr_closed : every (GhostNGram.checkLocal c3477M c3477S 2) c3477tr.values = true := by
  decide +kernel
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 2) c3477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944871170946) c3477tl c3477tr (by decide +kernel) c3477tl_closed c3477tr_closed
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 1205836477
noncomputable def c3478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f13fc0c0c00c0cf00fc0f0c
noncomputable def c3478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf33ec3fb3fec3cb3f2c0cb33203cb03e
noncomputable def c3478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3478tl c3478tr
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3478t⟩
theorem c3478tl_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tl.values = true := by
  decide +kernel
theorem c3478tr_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tr.values = true := by
  decide +kernel
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3478tl c3478tr (by decide +kernel) c3478tl_closed c3478tr_closed
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 1212236477
noncomputable def c3479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdc0c80f10f30fcc0fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c3479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0ccf0feccf80fe0ffb3f23fc8cf203cb0f20fcb03e
noncomputable def c3479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3479tl c3479tr
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3479t⟩
theorem c3479tl_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tl.values = true := by
  decide +kernel
theorem c3479tr_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tr.values = true := by
  decide +kernel
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3479tl c3479tr (by decide +kernel) c3479tl_closed c3479tr_closed
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 1215436477
noncomputable def c3480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3032ccc83f13f300f10f34c0c3c303f000c0cf03fc0ccc
noncomputable def c3480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff3cff833333cf33ec3fb3f2c3c83f2c0f83fe
noncomputable def c3480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3480tl c3480tr
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3480t⟩
theorem c3480tl_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tl.values = true := by
  decide +kernel
theorem c3480tr_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tr.values = true := by
  decide +kernel
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3480tl c3480tr (by decide +kernel) c3480tl_closed c3480tr_closed
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 1218636477
noncomputable def c3481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3cfcb332c3c83330f34f0c03c4ff000c0cf03033032
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3481t⟩
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481t.values = true := by
  decide +kernel
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 79452477
noncomputable def c3482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000c3fdcff703233300f100c0cf030330f1
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3482t⟩
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482t.values = true := by
  decide +kernel
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 143452477
noncomputable def c3483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0cb00e0ff40fdc3f73fd03c4ccc00c4cf000c0c3030330f1
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3483t⟩
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  decide +kernel
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 207452477
noncomputable def c3484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4cccf3300f133c3cf000c00f0c3c0c0c
noncomputable def c3484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc032c0cb00ecff4ffd3fc7ff10ff7ffd
noncomputable def c3484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3484tl c3484tr
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3484t⟩
theorem c3484tl_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tl.values = true := by
  decide +kernel
theorem c3484tr_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tr.values = true := by
  decide +kernel
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3484tl c3484tr (by decide +kernel) c3484tl_closed c3484tr_closed
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 271452477
noncomputable def c3485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000c3fdcff703233300f100c0cf030330f1
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3485t⟩
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  decide +kernel
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
noncomputable def c3486M : Machine 4 := unpackMachine4 399452477
noncomputable def c3486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f030cccf333cf000c303033c0c0c
noncomputable def c3486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff7032c03b3fd33c7cf10ff4ffd
noncomputable def c3486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3486tl c3486tr
noncomputable def c3486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3486t⟩
theorem c3486tl_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486tl.values = true := by
  decide +kernel
theorem c3486tr_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486tr.values = true := by
  decide +kernel
theorem c3486t_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3486tl c3486tr (by decide +kernel) c3486tl_closed c3486tr_closed
noncomputable def c3486 : VerifiedNonhalting4 := ⟨c3486M,
  GhostNGram.check_neverHalts c3486M c3486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3486t_closed)⟩
noncomputable def c3487M : Machine 4 := unpackMachine4 463452477
noncomputable def c3487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf032c0383fd03f70fdcff40f100c7031303003030c0cf033330f1
noncomputable def c3487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3487t⟩
theorem c3487t_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487t.values = true := by
  decide +kernel
noncomputable def c3487 : VerifiedNonhalting4 := ⟨c3487M,
  GhostNGram.check_neverHalts c3487M c3487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3487t_closed)⟩
noncomputable def c3488M : Machine 4 := unpackMachine4 527452477
noncomputable def c3488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4cccf3300f133c3cf000c00f0c3c0c0c
noncomputable def c3488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc032c0cb00ecff4ffd3fc7ff10ff7ffd
noncomputable def c3488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3488tl c3488tr
noncomputable def c3488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3488t⟩
theorem c3488tl_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488tl.values = true := by
  decide +kernel
theorem c3488tr_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488tr.values = true := by
  decide +kernel
theorem c3488t_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3488tl c3488tr (by decide +kernel) c3488tl_closed c3488tr_closed
noncomputable def c3488 : VerifiedNonhalting4 := ⟨c3488M,
  GhostNGram.check_neverHalts c3488M c3488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3488t_closed)⟩
noncomputable def c3489M : Machine 4 := unpackMachine4 719452477
noncomputable def c3489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038033cff70fd0ff7032c3c4ccc03c4cf000c0c3030300fd
noncomputable def c3489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3489t⟩
theorem c3489t_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489t.values = true := by
  decide +kernel
noncomputable def c3489 : VerifiedNonhalting4 := ⟨c3489M,
  GhostNGram.check_neverHalts c3489M c3489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3489t_closed)⟩
noncomputable def c3490M : Machine 4 := unpackMachine4 783452477
noncomputable def c3490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cccf330c31f3c0c0c00c3c3033c3c0c
noncomputable def c3490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fff7032c03b3fd33f7cfd0ff4ffd
noncomputable def c3490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3490tl c3490tr
noncomputable def c3490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3490t⟩
theorem c3490tl_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tl.values = true := by
  decide +kernel
theorem c3490tr_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tr.values = true := by
  decide +kernel
theorem c3490t_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3490tl c3490tr (by decide +kernel) c3490tl_closed c3490tr_closed
noncomputable def c3490 : VerifiedNonhalting4 := ⟨c3490M,
  GhostNGram.check_neverHalts c3490M c3490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3490t_closed)⟩
noncomputable def c3491M : Machine 4 := unpackMachine4 847452477
noncomputable def c3491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003b00ec0c83fdcff4c3203c70cc3330c0c00c0cf003330f1
noncomputable def c3491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3491t⟩
theorem c3491t_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491t.values = true := by
  decide +kernel
noncomputable def c3491 : VerifiedNonhalting4 := ⟨c3491M,
  GhostNGram.check_neverHalts c3491M c3491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3491t_closed)⟩
noncomputable def c3492M : Machine 4 := unpackMachine4 911452477
noncomputable def c3492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ccc03c4c0c00c0cf0f3c0ccc
noncomputable def c3492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cf032cff4ffdfff700e
noncomputable def c3492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3492tl c3492tr
noncomputable def c3492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3492t⟩
theorem c3492tl_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tl.values = true := by
  decide +kernel
theorem c3492tr_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tr.values = true := by
  decide +kernel
theorem c3492t_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3492tl c3492tr (by decide +kernel) c3492tl_closed c3492tr_closed
noncomputable def c3492 : VerifiedNonhalting4 := ⟨c3492M,
  GhostNGram.check_neverHalts c3492M c3492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3492t_closed)⟩
noncomputable def c3493M : Machine 4 := unpackMachine4 1039452477
noncomputable def c3493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cccf3300f133c3cf000c00f0c3c0c0c
noncomputable def c3493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffdc0cb00e0ff73fdcfc4ff1ffc4ffd
noncomputable def c3493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3493tl c3493tr
noncomputable def c3493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3493t⟩
theorem c3493tl_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tl.values = true := by
  decide +kernel
theorem c3493tr_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tr.values = true := by
  decide +kernel
theorem c3493t_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3493tl c3493tr (by decide +kernel) c3493tl_closed c3493tr_closed
noncomputable def c3493 : VerifiedNonhalting4 := ⟨c3493M,
  GhostNGram.check_neverHalts c3493M c3493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3493t_closed)⟩
noncomputable def c3494M : Machine 4 := unpackMachine4 1103452477
noncomputable def c3494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cc3fdcff703233300f100c0cf030330f1
noncomputable def c3494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3494t⟩
theorem c3494t_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494t.values = true := by
  decide +kernel
noncomputable def c3494 : VerifiedNonhalting4 := ⟨c3494M,
  GhostNGram.check_neverHalts c3494M c3494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3494t_closed)⟩
noncomputable def c3495M : Machine 4 := unpackMachine4 287452477
noncomputable def c3495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300f00ecff7032000c0f1c3c4c0c00c0cf033303fd
noncomputable def c3495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3495t⟩
theorem c3495t_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495t.values = true := by
  decide +kernel
noncomputable def c3495 : VerifiedNonhalting4 := ⟨c3495M,
  GhostNGram.check_neverHalts c3495M c3495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3495t_closed)⟩
noncomputable def c3496M : Machine 4 := unpackMachine4 543452477
noncomputable def c3496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc030038032c0cb00e0fc4ccc03c4cf000c00f030303fd
noncomputable def c3496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3496t⟩
theorem c3496t_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496t.values = true := by
  decide +kernel
noncomputable def c3496 : VerifiedNonhalting4 := ⟨c3496M,
  GhostNGram.check_neverHalts c3496M c3496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3496t_closed)⟩
noncomputable def c3497M : Machine 4 := unpackMachine4 927452477
noncomputable def c3497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33c0c8ffdfff700e03c4cccf333cf000c0cf030303fd
noncomputable def c3497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3497t⟩
theorem c3497t_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497t.values = true := by
  decide +kernel
noncomputable def c3497 : VerifiedNonhalting4 := ⟨c3497M,
  GhostNGram.check_neverHalts c3497M c3497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3497t_closed)⟩
noncomputable def c3498M : Machine 4 := unpackMachine4 1183452477
noncomputable def c3498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c3498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccf0cecf38c33c03b30e03cb0f2cfc80ce
noncomputable def c3498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3498tl c3498tr
noncomputable def c3498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3498t⟩
theorem c3498tl_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498tl.values = true := by
  decide +kernel
theorem c3498tr_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498tr.values = true := by
  decide +kernel
theorem c3498t_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3498tl c3498tr (by decide +kernel) c3498tl_closed c3498tr_closed
noncomputable def c3498 : VerifiedNonhalting4 := ⟨c3498M,
  GhostNGram.check_neverHalts c3498M c3498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3498t_closed)⟩
noncomputable def c3499M : Machine 4 := unpackMachine4 111452477
noncomputable def c3499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f030cccf333cf000c303033c0c0c
noncomputable def c3499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03fff7032c0fb3fd33c7cf10ff4ffd
noncomputable def c3499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3499tl c3499tr
noncomputable def c3499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3499t⟩
theorem c3499tl_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499tl.values = true := by
  decide +kernel
theorem c3499tr_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499tr.values = true := by
  decide +kernel
theorem c3499t_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3499tl c3499tr (by decide +kernel) c3499tl_closed c3499tr_closed
noncomputable def c3499 : VerifiedNonhalting4 := ⟨c3499M,
  GhostNGram.check_neverHalts c3499M c3499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3499t_closed)⟩
noncomputable def c3500M : Machine 4 := unpackMachine4 175452477
noncomputable def c3500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c0cb03e0ff40fdc3f73fd03c4cccc0c4cf000c0c3030330f1
noncomputable def c3500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3500t⟩
theorem c3500t_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500t.values = true := by
  decide +kernel
noncomputable def c3500 : VerifiedNonhalting4 := ⟨c3500M,
  GhostNGram.check_neverHalts c3500M c3500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3500t_closed)⟩
noncomputable def c3501M : Machine 4 := unpackMachine4 239452477
noncomputable def c3501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300c3fdcff703233300f100c0cf030330f1
noncomputable def c3501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3501t⟩
theorem c3501t_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501t.values = true := by
  decide +kernel
noncomputable def c3501 : VerifiedNonhalting4 := ⟨c3501M,
  GhostNGram.check_neverHalts c3501M c3501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3501t_closed)⟩
noncomputable def c3502M : Machine 4 := unpackMachine4 303452477
noncomputable def c3502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300f03ecff7032000c0f1c3c4c0c00c0cf033303fd
noncomputable def c3502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3502t⟩
theorem c3502t_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502t.values = true := by
  decide +kernel
noncomputable def c3502 : VerifiedNonhalting4 := ⟨c3502M,
  GhostNGram.check_neverHalts c3502M c3502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3502t_closed)⟩
noncomputable def c3503M : Machine 4 := unpackMachine4 431452477
noncomputable def c3503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f13030cccf333cf000330f000c00f033c300c
noncomputable def c3503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300fffd00cb0320ff73fdcfc4ff1ffc4ffd
noncomputable def c3503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3503tl c3503tr
noncomputable def c3503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3503t⟩
theorem c3503tl_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tl.values = true := by
  decide +kernel
theorem c3503tr_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tr.values = true := by
  decide +kernel
theorem c3503t_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3503tl c3503tr (by decide +kernel) c3503tl_closed c3503tr_closed
noncomputable def c3503 : VerifiedNonhalting4 := ⟨c3503M,
  GhostNGram.check_neverHalts c3503M c3503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3503t_closed)⟩
noncomputable def c3504M : Machine 4 := unpackMachine4 495452477
noncomputable def c3504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f032c0f83fd03f70fdcff403d03c70f1303003030c0cf0333303d
noncomputable def c3504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3504t⟩
theorem c3504t_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504t.values = true := by
  decide +kernel
noncomputable def c3504 : VerifiedNonhalting4 := ⟨c3504M,
  GhostNGram.check_neverHalts c3504M c3504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3504t_closed)⟩
noncomputable def c3505M : Machine 4 := unpackMachine4 559452477
noncomputable def c3505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c03cff703200f80f1c3c4c0c00c0cf033303fd
noncomputable def c3505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3505t⟩
theorem c3505t_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505t.values = true := by
  decide +kernel
noncomputable def c3505 : VerifiedNonhalting4 := ⟨c3505M,
  GhostNGram.check_neverHalts c3505M c3505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3505t_closed)⟩
noncomputable def c3506M : Machine 4 := unpackMachine4 751452477
noncomputable def c3506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f030cccf333cf000c3c3033c0c0c
noncomputable def c3506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fff7032c0fb3fd33f7cfd0ff4ffd
noncomputable def c3506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3506tl c3506tr
noncomputable def c3506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3506t⟩
theorem c3506tl_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tl.values = true := by
  decide +kernel
theorem c3506tr_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tr.values = true := by
  decide +kernel
theorem c3506t_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3506tl c3506tr (by decide +kernel) c3506tl_closed c3506tr_closed
noncomputable def c3506 : VerifiedNonhalting4 := ⟨c3506M,
  GhostNGram.check_neverHalts c3506M c3506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3506t_closed)⟩
noncomputable def c3507M : Machine 4 := unpackMachine4 815452477
noncomputable def c3507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cccf333c31f3c0c0c00c3c3033c3c0c
noncomputable def c3507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fff7032c0fb3fd33f7cfd0ff4ffd
noncomputable def c3507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3507tl c3507tr
noncomputable def c3507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3507t⟩
theorem c3507tl_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tl.values = true := by
  decide +kernel
theorem c3507tr_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tr.values = true := by
  decide +kernel
theorem c3507t_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3507tl c3507tr (by decide +kernel) c3507tl_closed c3507tr_closed
noncomputable def c3507 : VerifiedNonhalting4 := ⟨c3507M,
  GhostNGram.check_neverHalts c3507M c3507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3507t_closed)⟩
noncomputable def c3508M : Machine 4 := unpackMachine4 879452477
noncomputable def c3508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c33cff7032f0c80f1c3c4c0c00c0cf033303fd
noncomputable def c3508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3508t⟩
theorem c3508t_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508t.values = true := by
  decide +kernel
noncomputable def c3508 : VerifiedNonhalting4 := ⟨c3508M,
  GhostNGram.check_neverHalts c3508M c3508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3508t_closed)⟩
noncomputable def c3509M : Machine 4 := unpackMachine4 943452477
noncomputable def c3509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03e30cfffdcff4ffdc0cb0f1f3300f1303003033c3cf033303fd
noncomputable def c3509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3509t⟩
theorem c3509t_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509t.values = true := by
  decide +kernel
noncomputable def c3509 : VerifiedNonhalting4 := ⟨c3509M,
  GhostNGram.check_neverHalts c3509M c3509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3509t_closed)⟩
noncomputable def c3510M : Machine 4 := unpackMachine4 1071452477
noncomputable def c3510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0c83fdcff403e03c70cc3330c0c00c0cf003330f1
noncomputable def c3510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3510t⟩
theorem c3510t_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510t.values = true := by
  decide +kernel
noncomputable def c3510 : VerifiedNonhalting4 := ⟨c3510M,
  GhostNGram.check_neverHalts c3510M c3510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3510t_closed)⟩
noncomputable def c3511M : Machine 4 := unpackMachine4 1135452477
noncomputable def c3511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30cf3fdc3f43fdc0c80f1c3c4c0c00c0cf033300fd
noncomputable def c3511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3511t⟩
theorem c3511t_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511t.values = true := by
  decide +kernel
noncomputable def c3511 : VerifiedNonhalting4 := ⟨c3511M,
  GhostNGram.check_neverHalts c3511M c3511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3511t_closed)⟩
noncomputable def c3512M : Machine 4 := unpackMachine4 575452477
noncomputable def c3512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c3512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0fecff80c3c0f833ecccb0f2cfcb33e
noncomputable def c3512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3512tl c3512tr
noncomputable def c3512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3512t⟩
theorem c3512tl_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tl.values = true := by
  decide +kernel
theorem c3512tr_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tr.values = true := by
  decide +kernel
theorem c3512t_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3512tl c3512tr (by decide +kernel) c3512tl_closed c3512tr_closed
noncomputable def c3512 : VerifiedNonhalting4 := ⟨c3512M,
  GhostNGram.check_neverHalts c3512M c3512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3512t_closed)⟩
noncomputable def c3513M : Machine 4 := unpackMachine4 1215452477
noncomputable def c3513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300f10fc4c0c00c0cf00fc0ccc
noncomputable def c3513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fcb03ec3fb3fe
noncomputable def c3513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3513tl c3513tr
noncomputable def c3513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3513t⟩
theorem c3513tl_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tl.values = true := by
  decide +kernel
theorem c3513tr_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tr.values = true := by
  decide +kernel
theorem c3513t_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3513tl c3513tr (by decide +kernel) c3513tl_closed c3513tr_closed
noncomputable def c3513 : VerifiedNonhalting4 := ⟨c3513M,
  GhostNGram.check_neverHalts c3513M c3513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3513t_closed)⟩
noncomputable def c3514M : Machine 4 := unpackMachine4 2660477
noncomputable def c3514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff70320ff4cfdf3f4ffd03c4c0cf0c4cf000c3c30f3c3c3d
noncomputable def c3514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3514t⟩
theorem c3514t_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514t.values = true := by
  decide +kernel
noncomputable def c3514 : VerifiedNonhalting4 := ⟨c3514M,
  GhostNGram.check_neverHalts c3514M c3514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3514t_closed)⟩
noncomputable def c3515M : Machine 4 := unpackMachine4 1295468477
noncomputable def c3515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3fdc0c8cce03c70f100c0cf030303fd
noncomputable def c3515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3515t⟩
theorem c3515t_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515t.values = true := by
  decide +kernel
noncomputable def c3515 : VerifiedNonhalting4 := ⟨c3515M,
  GhostNGram.check_neverHalts c3515M c3515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3515t_closed)⟩
noncomputable def c3516M : Machine 4 := unpackMachine4 20495468477
noncomputable def c3516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03233380f100c0cf030303fd
noncomputable def c3516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3516t⟩
theorem c3516t_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516t.values = true := by
  decide +kernel
noncomputable def c3516 : VerifiedNonhalting4 := ⟨c3516M,
  GhostNGram.check_neverHalts c3516M c3516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3516t_closed)⟩
noncomputable def c3517M : Machine 4 := unpackMachine4 21775468477
noncomputable def c3517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bccefff43fd3ff703233c7c0c03c7cf000c0cf03033cf1
noncomputable def c3517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3517t⟩
theorem c3517t_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517t.values = true := by
  decide +kernel
noncomputable def c3517 : VerifiedNonhalting4 := ⟨c3517M,
  GhostNGram.check_neverHalts c3517M c3517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3517t_closed)⟩
noncomputable def c3518M : Machine 4 := unpackMachine4 23055468477
noncomputable def c3518tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc0ff30300c00f3033cc0cfc00ff0000c030f000fc03ff0
noncomputable def c3518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f203fc830f200fc8c3f2300c800f203fc403fd03ff4c0f2
noncomputable def c3518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3518tll c3518tlr
noncomputable def c3518trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce000fc33ce03f38cfce0c33803ce0ffc800ce30338c3ce
noncomputable def c3518trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc3ff03fff0fff303fc03ff300fc00ffc03ff03ff
noncomputable def c3518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c3518trl c3518trr
noncomputable def c3518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c3518tl c3518tr
noncomputable def c3518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3518t⟩
theorem c3518tll_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518tll.values = true := by
  decide +kernel
theorem c3518tlr_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518tlr.values = true := by
  decide +kernel
theorem c3518tl_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3518tll c3518tlr (by decide +kernel) c3518tll_closed c3518tlr_closed
theorem c3518trl_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518trl.values = true := by
  decide +kernel
theorem c3518trr_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518trr.values = true := by
  decide +kernel
theorem c3518tr_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c3518trl c3518trr (by decide +kernel) c3518trl_closed c3518trr_closed
theorem c3518t_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c3518tl c3518tr (by decide +kernel) c3518tl_closed c3518tr_closed
noncomputable def c3518 : VerifiedNonhalting4 := ⟨c3518M,
  GhostNGram.check_neverHalts c3518M c3518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3518t_closed)⟩
noncomputable def c3519M : Machine 4 := unpackMachine4 2591468477
noncomputable def c3519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f03233380f100c0cf030303fd
noncomputable def c3519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3519t⟩
theorem c3519t_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519t.values = true := by
  decide +kernel
noncomputable def c3519 : VerifiedNonhalting4 := ⟨c3519M,
  GhostNGram.check_neverHalts c3519M c3519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3519t_closed)⟩
noncomputable def c3520M : Machine 4 := unpackMachine4 7711468477
noncomputable def c3520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3830fcfcb332c3c8cce0ff4f0c03c4ff000c0cf03033032
noncomputable def c3520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3520t⟩
theorem c3520t_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520t.values = true := by
  decide +kernel
noncomputable def c3520 : VerifiedNonhalting4 := ⟨c3520M,
  GhostNGram.check_neverHalts c3520M c3520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3520t_closed)⟩
noncomputable def c3521M : Machine 4 := unpackMachine4 8991468477
noncomputable def c3521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4f0c00c40f133c0ff000c0c303cc0c0c
noncomputable def c3521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccce3f3800fcfc8c0ec0cb332c3c8f0e
noncomputable def c3521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3521tl c3521tr
noncomputable def c3521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3521t⟩
theorem c3521tl_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tl.values = true := by
  decide +kernel
theorem c3521tr_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tr.values = true := by
  decide +kernel
theorem c3521t_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3521tl c3521tr (by decide +kernel) c3521tl_closed c3521tr_closed
noncomputable def c3521 : VerifiedNonhalting4 := ⟨c3521M,
  GhostNGram.check_neverHalts c3521M c3521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3521t_closed)⟩
noncomputable def c3522M : Machine 4 := unpackMachine4 14111468477
noncomputable def c3522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff03233380f100c0cf030303fd
noncomputable def c3522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3522t⟩
theorem c3522t_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522t.values = true := by
  decide +kernel
noncomputable def c3522 : VerifiedNonhalting4 := ⟨c3522M,
  GhostNGram.check_neverHalts c3522M c3522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3522t_closed)⟩
noncomputable def c3523M : Machine 4 := unpackMachine4 15391468477
noncomputable def c3523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4c0c00c0cf0f3c3c0c
noncomputable def c3523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce3ff7ffdc0cbcce
noncomputable def c3523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3523tl c3523tr
noncomputable def c3523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3523t⟩
theorem c3523tl_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523tl.values = true := by
  decide +kernel
theorem c3523tr_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523tr.values = true := by
  decide +kernel
theorem c3523t_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3523tl c3523tr (by decide +kernel) c3523tl_closed c3523tr_closed
noncomputable def c3523 : VerifiedNonhalting4 := ⟨c3523M,
  GhostNGram.check_neverHalts c3523M c3523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3523t_closed)⟩
noncomputable def c3524M : Machine 4 := unpackMachine4 21791468477
noncomputable def c3524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3833fcfcb332c3c8cce0ff4f0c03c4ff000c0cf03033032
noncomputable def c3524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3524t⟩
theorem c3524t_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524t.values = true := by
  decide +kernel
noncomputable def c3524 : VerifiedNonhalting4 := ⟨c3524M,
  GhostNGram.check_neverHalts c3524M c3524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3524t_closed)⟩
noncomputable def c3525M : Machine 4 := unpackMachine4 1327468477
noncomputable def c3525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3fbffd0ff4ffdc0c8cf1f0300f1f3c0030c0c0cf03033cf1
noncomputable def c3525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3525t⟩
theorem c3525t_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525t.values = true := by
  decide +kernel
noncomputable def c3525 : VerifiedNonhalting4 := ⟨c3525M,
  GhostNGram.check_neverHalts c3525M c3525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3525t_closed)⟩
noncomputable def c3526M : Machine 4 := unpackMachine4 3887468477
noncomputable def c3526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc0ffff703233f80f10ff7cf000c0cf03030ffd
noncomputable def c3526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3526t⟩
theorem c3526t_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526t.values = true := by
  decide +kernel
noncomputable def c3526 : VerifiedNonhalting4 := ⟨c3526M,
  GhostNGram.check_neverHalts c3526M c3526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3526t_closed)⟩
noncomputable def c3527M : Machine 4 := unpackMachine4 7727468477
noncomputable def c3527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f03233f80f100c0cf030303fd
noncomputable def c3527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3527t⟩
theorem c3527t_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527t.values = true := by
  decide +kernel
noncomputable def c3527 : VerifiedNonhalting4 := ⟨c3527M,
  GhostNGram.check_neverHalts c3527M c3527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3527t_closed)⟩
noncomputable def c3528M : Machine 4 := unpackMachine4 23087468477
noncomputable def c3528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03233f80f100c0cf030303fd
noncomputable def c3528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3528t⟩
theorem c3528t_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528t.values = true := by
  decide +kernel
noncomputable def c3528 : VerifiedNonhalting4 := ⟨c3528M,
  GhostNGram.check_neverHalts c3528M c3528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3528t_closed)⟩
noncomputable def c3529M : Machine 4 := unpackMachine4 7743468477
noncomputable def c3529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffec3cb032cccb3f203c4c0c3c30cf000c03303fc03fd
noncomputable def c3529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3529t⟩
theorem c3529t_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529t.values = true := by
  decide +kernel
noncomputable def c3529 : VerifiedNonhalting4 := ⟨c3529M,
  GhostNGram.check_neverHalts c3529M c3529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3529t_closed)⟩
noncomputable def c3530M : Machine 4 := unpackMachine4 9023468477
noncomputable def c3530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f3c3fdc0c8cfe303033100c0cf03fc00f1
noncomputable def c3530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3530t⟩
theorem c3530t_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530t.values = true := by
  decide +kernel
noncomputable def c3530 : VerifiedNonhalting4 := ⟨c3530M,
  GhostNGram.check_neverHalts c3530M c3530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3530t_closed)⟩
noncomputable def c3531M : Machine 4 := unpackMachine4 16703468477
noncomputable def c3531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03233f80f100c0cf030303fd
noncomputable def c3531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3531t⟩
theorem c3531t_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531t.values = true := by
  decide +kernel
noncomputable def c3531 : VerifiedNonhalting4 := ⟨c3531M,
  GhostNGram.check_neverHalts c3531M c3531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3531t_closed)⟩
noncomputable def c3532M : Machine 4 := unpackMachine4 1289076477
noncomputable def c3532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c40f1c3c7cccf030ccc00c700c33c3cf003c0030c0c0c30c3c0c0c
noncomputable def c3532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333f032fff4032c03b3fdc3f43fdffc43f1cfc4ff103f4ffd
noncomputable def c3532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3532tl c3532tr
noncomputable def c3532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3532t⟩
theorem c3532tl_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532tl.values = true := by
  decide +kernel
theorem c3532tr_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532tr.values = true := by
  decide +kernel
theorem c3532t_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3532tl c3532tr (by decide +kernel) c3532tl_closed c3532tr_closed
noncomputable def c3532 : VerifiedNonhalting4 := ⟨c3532M,
  GhostNGram.check_neverHalts c3532M c3532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3532t_closed)⟩
noncomputable def c3533M : Machine 4 := unpackMachine4 1321076477
noncomputable def c3533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c40f1c3c7cccf030ccc30c700c33c3cf003c0030c0c3c30c3c0c0c
noncomputable def c3533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333f032fff4032c0fb3fdf3f43fdffc43f1cfc4ff133f4ffd
noncomputable def c3533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3533tl c3533tr
noncomputable def c3533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3533t⟩
theorem c3533tl_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tl.values = true := by
  decide +kernel
theorem c3533tr_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tr.values = true := by
  decide +kernel
theorem c3533t_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3533tl c3533tr (by decide +kernel) c3533tl_closed c3533tr_closed
noncomputable def c3533 : VerifiedNonhalting4 := ⟨c3533M,
  GhostNGram.check_neverHalts c3533M c3533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3533t_closed)⟩
noncomputable def c3534M : Machine 4 := unpackMachine4 2626676477
noncomputable def c3534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0300f1c3c7cf000c303033c0c0c
noncomputable def c3534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc0c8c03333cffdc0f43fdcff7ffd
noncomputable def c3534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3534tl c3534tr
noncomputable def c3534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3534t⟩
theorem c3534tl_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tl.values = true := by
  decide +kernel
theorem c3534tr_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tr.values = true := by
  decide +kernel
theorem c3534t_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3534tl c3534tr (by decide +kernel) c3534tl_closed c3534tr_closed
noncomputable def c3534 : VerifiedNonhalting4 := ⟨c3534M,
  GhostNGram.check_neverHalts c3534M c3534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3534t_closed)⟩
noncomputable def c3535M : Machine 4 := unpackMachine4 2690676477
noncomputable def c3535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc03303f3fdc3f43fdc0cb03d03c70f1303003030c0cf0c0c40fd
noncomputable def c3535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3535t⟩
theorem c3535t_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535t.values = true := by
  decide +kernel
noncomputable def c3535 : VerifiedNonhalting4 := ⟨c3535M,
  GhostNGram.check_neverHalts c3535M c3535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3535t_closed)⟩
noncomputable def c3536M : Machine 4 := unpackMachine4 2754676477
noncomputable def c3536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03333c3fdcff703203c70f100c0cf0303303d
noncomputable def c3536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3536t⟩
theorem c3536t_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536t.values = true := by
  decide +kernel
noncomputable def c3536 : VerifiedNonhalting4 := ⟨c3536M,
  GhostNGram.check_neverHalts c3536M c3536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3536t_closed)⟩
noncomputable def c3537M : Machine 4 := unpackMachine4 2818676477
noncomputable def c3537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03333c003cff7032c00f0f1c0f4c0c00c0cf003c43fd
noncomputable def c3537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3537t⟩
theorem c3537t_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537t.values = true := by
  decide +kernel
noncomputable def c3537 : VerifiedNonhalting4 := ⟨c3537M,
  GhostNGram.check_neverHalts c3537M c3537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3537t_closed)⟩
noncomputable def c3538M : Machine 4 := unpackMachine4 3010676477
noncomputable def c3538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cccf0ff73fdc0cb0f100f4c0c00c0cf003c703d
noncomputable def c3538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3538t⟩
theorem c3538t_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538t.values = true := by
  decide +kernel
noncomputable def c3538 : VerifiedNonhalting4 := ⟨c3538M,
  GhostNGram.check_neverHalts c3538M c3538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3538t_closed)⟩
noncomputable def c3539M : Machine 4 := unpackMachine4 3138676477
noncomputable def c3539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0c40f1c3c4c0c00c0c3033c0031
noncomputable def c3539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf003f00f303f032c3f43fdcff4c03
noncomputable def c3539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3539tl c3539tr
noncomputable def c3539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3539t⟩
theorem c3539tl_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tl.values = true := by
  decide +kernel
theorem c3539tr_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tr.values = true := by
  decide +kernel
theorem c3539t_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3539tl c3539tr (by decide +kernel) c3539tl_closed c3539tr_closed
noncomputable def c3539 : VerifiedNonhalting4 := ⟨c3539M,
  GhostNGram.check_neverHalts c3539M c3539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3539t_closed)⟩
noncomputable def c3540M : Machine 4 := unpackMachine4 3266676477
noncomputable def c3540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd03c70f1c0f7cf03033c3000c0c3033c3031
noncomputable def c3540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f3ff7ffdf3f43fdcff7032
noncomputable def c3540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3540tl c3540tr
noncomputable def c3540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3540t⟩
theorem c3540tl_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tl.values = true := by
  decide +kernel
theorem c3540tr_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tr.values = true := by
  decide +kernel
theorem c3540t_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3540tl c3540tr (by decide +kernel) c3540tl_closed c3540tr_closed
noncomputable def c3540 : VerifiedNonhalting4 := ⟨c3540M,
  GhostNGram.check_neverHalts c3540M c3540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3540t_closed)⟩
noncomputable def c3541M : Machine 4 := unpackMachine4 3330676477
noncomputable def c3541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fdf0c40f1c3c7cf03033c3000c0c3033c3031
noncomputable def c3541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30ccc0ff03cffdfff43fd33f7cfdcff7032
noncomputable def c3541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3541tl c3541tr
noncomputable def c3541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3541t⟩
theorem c3541tl_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tl.values = true := by
  decide +kernel
theorem c3541tr_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tr.values = true := by
  decide +kernel
theorem c3541t_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3541tl c3541tr (by decide +kernel) c3541tl_closed c3541tr_closed
noncomputable def c3541 : VerifiedNonhalting4 := ⟨c3541M,
  GhostNGram.check_neverHalts c3541M c3541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3541t_closed)⟩
noncomputable def c3542M : Machine 4 := unpackMachine4 3458676477
noncomputable def c3542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333f0323ff7ffd30cc3fdc3c703d303003033c3cf003c73fd
noncomputable def c3542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3542t⟩
theorem c3542t_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542t.values = true := by
  decide +kernel
noncomputable def c3542 : VerifiedNonhalting4 := ⟨c3542M,
  GhostNGram.check_neverHalts c3542M c3542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3542t_closed)⟩
noncomputable def c3543M : Machine 4 := unpackMachine4 3650676477
noncomputable def c3543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc33303f3fdc3f43fdc0cb03d03c70f1303003030c0cf0c0c40fd
noncomputable def c3543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3543t⟩
theorem c3543t_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543t.values = true := by
  decide +kernel
noncomputable def c3543 : VerifiedNonhalting4 := ⟨c3543M,
  GhostNGram.check_neverHalts c3543M c3543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3543t_closed)⟩
noncomputable def c3544M : Machine 4 := unpackMachine4 3778676477
noncomputable def c3544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33cccf30cf3fdc0c80cfc0f70f100f4c0c00c0cf003c43fd
noncomputable def c3544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3544t⟩
theorem c3544t_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544t.values = true := by
  decide +kernel
noncomputable def c3544 : VerifiedNonhalting4 := ⟨c3544M,
  GhostNGram.check_neverHalts c3544M c3544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3544t_closed)⟩
noncomputable def c3545M : Machine 4 := unpackMachine4 3849076477
noncomputable def c3545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccfc038c0fcff70fd0ff7032c3c403103c4cf000c0c3030300fd
noncomputable def c3545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3545t⟩
theorem c3545t_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545t.values = true := by
  decide +kernel
noncomputable def c3545 : VerifiedNonhalting4 := ⟨c3545M,
  GhostNGram.check_neverHalts c3545M c3545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3545t_closed)⟩
noncomputable def c3546M : Machine 4 := unpackMachine4 3881076477
noncomputable def c3546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30c40f1c3c7cf000c3c3033c0c0c
noncomputable def c3546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc0fbc0f333fffd0ff73fd3ff7032
noncomputable def c3546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3546tl c3546tr
noncomputable def c3546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3546t⟩
theorem c3546tl_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546tl.values = true := by
  decide +kernel
theorem c3546tr_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546tr.values = true := by
  decide +kernel
theorem c3546t_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3546tl c3546tr (by decide +kernel) c3546tl_closed c3546tr_closed
noncomputable def c3546 : VerifiedNonhalting4 := ⟨c3546M,
  GhostNGram.check_neverHalts c3546M c3546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3546t_closed)⟩
noncomputable def c3547M : Machine 4 := unpackMachine4 5186676477
noncomputable def c3547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333f3fdc0c800303c70f100c0cf030303fd
noncomputable def c3547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3547t⟩
theorem c3547t_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547t.values = true := by
  decide +kernel
noncomputable def c3547 : VerifiedNonhalting4 := ⟨c3547M,
  GhostNGram.check_neverHalts c3547M c3547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3547t_closed)⟩
noncomputable def c3548M : Machine 4 := unpackMachine4 5250676477
noncomputable def c3548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4c0c00c0c3033c0031
noncomputable def c3548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00f303c0030ff73fdc0cb003
noncomputable def c3548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3548tl c3548tr
noncomputable def c3548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3548t⟩
theorem c3548tl_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tl.values = true := by
  decide +kernel
theorem c3548tr_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tr.values = true := by
  decide +kernel
theorem c3548t_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3548tl c3548tr (by decide +kernel) c3548tl_closed c3548tr_closed
noncomputable def c3548 : VerifiedNonhalting4 := ⟨c3548M,
  GhostNGram.check_neverHalts c3548M c3548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3548t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
