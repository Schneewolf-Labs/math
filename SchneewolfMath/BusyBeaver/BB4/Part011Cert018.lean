import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c459M : Machine 4 := unpackMachine4 21803489587
noncomputable def c459tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xea7a900053bc4033a900053bc40019dcdf79ba4000009df7953000000cdf7953000000000535100019d00053ba4675270000010000000000001000008700000100ea627000001000019d9df79ba4
noncomputable def c459tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x22010000000a6a20100087000027cc0008714efb7e400087de6fb7e4ea7a9cdf79bc4033a9cdf79bc4ea7a99df79bc4033a99df79bc44c7a99df79bc44c7a9cdf79bc4
noncomputable def c459tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1345428570586052) c459tlll c459tllr
noncomputable def c459tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x33a914efbcf50000c14efbcf58f5310000299d0000014efb63100000de6fb631033a90000299d4f5310000299d00000009f561100000bedf5611000040000299d675310000299d
noncomputable def c459tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4f5310000038a675310000038a8f531de6fbcf5000040000038a033a90000038a0000cde6fbcf54f531de6fbcf56753114efbcf58f53114efbcf5033a9de6fbcf567531de6fbcf5
noncomputable def c459tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1395491060301045) c459tlrl c459tlrr
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3203572225) c459tll c459tlr
noncomputable def c459trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xc9df6fed60000ccdf6fed6033a9000028ce4c7a9000028ce0000c0004fed60019d14efb4be0019dde6fb4be00004cdf793aa00004000533aa000049df793aa0019d000024beea7a9000028ce
noncomputable def c459trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x33a914efb8e64c7a914efb8e60019dcdf794deea63dcdf794deea7a914efb8e60019d9df794deea63d9df794de0019d000534deea63d000534de6753d9df794de6753dcdf794de
noncomputable def c459trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1817754714059998) c459trll c459trlr
noncomputable def c459trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4f531bef37eee67531bef37eee8f53100a77eee033a9bef37eee0000cbef37eee0000c00a77eee4f53100a77eee033a9de6fb8e64c7a9de6fb8e6033a900a77eee6753100a77eee
noncomputable def c459trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xc00a77df70000cbef37df76753dbef37da70019dbef37da7ea63dbef37da76753d00a77da70019d00a77da7000040004fa9f000049df6fa9f00004cdf6fa9fea63d00a77da7
noncomputable def c459trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2521393819516654) c459trrl c459trrr
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4124997697124582) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2521390615888778) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xde6fb14efbcdf799df79bef3700a7700053cdf6f9df6f0004f0000200000), (unpackWindows 12 4 5 0xea63d0019d6753d8f531675314f5310000c4c7a9033a9ea7a90000400000), c459t⟩
theorem c459tlll_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tlll.values = true := by
  decide +kernel
theorem c459tllr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tllr.values = true := by
  decide +kernel
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1345428570586052) c459tlll c459tllr (by decide +kernel) c459tlll_closed c459tllr_closed
theorem c459tlrl_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tlrl.values = true := by
  decide +kernel
theorem c459tlrr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tlrr.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1395491060301045) c459tlrl c459tlrr (by decide +kernel) c459tlrl_closed c459tlrr_closed
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3203572225) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trll_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trll.values = true := by
  decide +kernel
theorem c459trlr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trlr.values = true := by
  decide +kernel
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1817754714059998) c459trll c459trlr (by decide +kernel) c459trll_closed c459trlr_closed
theorem c459trrl_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trrl.values = true := by
  decide +kernel
theorem c459trrr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trrr.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2521393819516654) c459trrl c459trrr (by decide +kernel) c459trrl_closed c459trrr_closed
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 3) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4124997697124582) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 3) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2521390615888778) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 21806689587
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c100f4ffc00043010f00c3c0000c000300cfc
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f03fccff0fc80fe0ff403203c83fe
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 782697207
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003b00e00c803dc0f7032c304c0103040010000c00c004cc1
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 2126697207
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 3406697207
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 4686697207
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 5966697207
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 8526697207
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 9806697207
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 11086697207
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 12366697207
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 14926697207
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 16206697207
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100f43c1c304cc1cf070013007c000000c0000040c1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03fc0380cec33b03230cb0fd30f40fd00c800e
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 17486697207
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 18766697207
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8ffdfff7cfd03f4cfd0ff4c3d0f0403d00040003003c000307c3d
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f30cfc330f3bc3200380ce00ccc3f
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 22606697207
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033803330c80fd00c800e00f40c10f07c000000c000004c3d
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 25166697207
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f4c3d3f043c1cf0403dc3070010307c000000c000004cc1
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f300ff033c33803303cf00e3038c32c3f403200380ce
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1038697227
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c004c010c070c03030c0000030000300001
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cc0f2c3c800ec0f4032c304cc100f7032
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1038697247
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070010c07301c300c0c0000c000300001
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f2003b00ec0f4032c304cc100f40f2
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 1038697267
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070010c07301c300c0c0000c000300001
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f2003b00e00cb032330403dc0f40f2
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 1038697327
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc032030403d03c8c0c00040c00000c000030301
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 1038697347
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3803300f403203c80010c040c00000c0030300c1
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 1038697367
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3803300f403203c80010c040c00000c0030300c1
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1038697447
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01f004301cc04c3c00040c00000c00c303001
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03803303cb0f2003b03d00cbcc1c304cc100f7032
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1038697527
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc03f0cfc0ff03c00000c000300c3c
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f200380320c040c100f40f2
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 1166697227
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c010304c0c00030003000001
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c800ec03b03200f703d00c80f2
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 1166697247
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00ec0380f2c0f4032c3c8cc103070c100040003000c0cc00403d
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 1166697267
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3040010000c003033001
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00ec0380f2c0f4032c0cb0f2
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 1166697447
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c3040010000c0030f3001
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c800ec03b03200f703d00c80f2
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1166697527
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0c3c0000c000f000fc
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f200380320c040c100f40f2
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 798697207
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c004c010000c000007c01
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cc00ec0f4032c0cb00e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 862697287
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f400fd000f4f3c1fcf04303d00307f00c00004f0000000030003c03003c1
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333fcccfc033f0338003300ccff0f20003b3032000c830320c3c800ce
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1054697287
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0030c00f30033c00cc003f000000030000f00000c0
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3d003040cc1000f400010f030330c0fc300301
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0e000380c0e00c3800f203cf40032030c80cf2
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3303ccccf330fccc333300cc0c33330cccf33
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
