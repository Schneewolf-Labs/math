import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c4893M : Machine 4 := unpackMachine4 1048731477
noncomputable def c4893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43fc0304c3df0f0cfc00c3c3033c3cfc
noncomputable def c4893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f038ccef0cfc3233f7cfd0ff4332
noncomputable def c4893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4893tl c4893tr
noncomputable def c4893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4893t⟩
theorem c4893tl_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893tl.values = true := by
  decide +kernel
theorem c4893tr_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893tr.values = true := by
  decide +kernel
theorem c4893t_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4893tl c4893tr (by decide +kernel) c4893tl_closed c4893tr_closed
noncomputable def c4893 : VerifiedNonhalting4 := ⟨c4893M,
  GhostNGram.check_neverHalts c4893M c4893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4893t_closed)⟩
noncomputable def c4894M : Machine 4 := unpackMachine4 4895043477
noncomputable def c4894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccb032c3040320ccb3fc3ff30fc00c00fc0ff00c1
noncomputable def c4894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f3c3cc0f003f00f0c3cc3333ccccec3c8c0ef33bcf3
noncomputable def c4894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4894tl c4894tr
noncomputable def c4894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4894t⟩
theorem c4894tl_closed : every (GhostNGram.checkLocal c4894M c4894S 1) c4894tl.values = true := by
  decide +kernel
theorem c4894tr_closed : every (GhostNGram.checkLocal c4894M c4894S 1) c4894tr.values = true := by
  decide +kernel
theorem c4894t_closed : every (GhostNGram.checkLocal c4894M c4894S 1) c4894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4894tl c4894tr (by decide +kernel) c4894tl_closed c4894tr_closed
noncomputable def c4894 : VerifiedNonhalting4 := ⟨c4894M,
  GhostNGram.check_neverHalts c4894M c4894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4894t_closed)⟩
noncomputable def c4895M : Machine 4 := unpackMachine4 1061451477
noncomputable def c4895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13337ffccff0ffc0304cfcf3f303c00c3c30f0f03fc
noncomputable def c4895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf333fbcfef0ccf32fcc833230cbc32cccbc3e
noncomputable def c4895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4895tl c4895tr
noncomputable def c4895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4895t⟩
theorem c4895tl_closed : every (GhostNGram.checkLocal c4895M c4895S 1) c4895tl.values = true := by
  decide +kernel
theorem c4895tr_closed : every (GhostNGram.checkLocal c4895M c4895S 1) c4895tr.values = true := by
  decide +kernel
theorem c4895t_closed : every (GhostNGram.checkLocal c4895M c4895S 1) c4895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4895tl c4895tr (by decide +kernel) c4895tl_closed c4895tr_closed
noncomputable def c4895 : VerifiedNonhalting4 := ⟨c4895M,
  GhostNGram.check_neverHalts c4895M c4895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4895t_closed)⟩
noncomputable def c4896M : Machine 4 := unpackMachine4 1061459477
noncomputable def c4896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33370c1c0340013ff3ffc03043fc33f3cfc03f0030f0c3c3cc3f33fc
noncomputable def c4896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f3fbc3e33f8c33fccb3323ccbc3200cb0320cc8c3e
noncomputable def c4896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4896tl c4896tr
noncomputable def c4896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4896t⟩
theorem c4896tl_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896tl.values = true := by
  decide +kernel
theorem c4896tr_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896tr.values = true := by
  decide +kernel
theorem c4896t_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4896tl c4896tr (by decide +kernel) c4896tl_closed c4896tr_closed
noncomputable def c4896 : VerifiedNonhalting4 := ⟨c4896M,
  GhostNGram.check_neverHalts c4896M c4896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4896t_closed)⟩
noncomputable def c4897M : Machine 4 := unpackMachine4 1061467477
noncomputable def c4897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd0304ffcfff30c10ff0cfcf3f3c3000c0c30f0f33fc
noncomputable def c4897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f3fbc3e33fbc3300f8f32fcc8332f337c32cccb03e
noncomputable def c4897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4897tl c4897tr
noncomputable def c4897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4897t⟩
theorem c4897tl_closed : every (GhostNGram.checkLocal c4897M c4897S 1) c4897tl.values = true := by
  decide +kernel
theorem c4897tr_closed : every (GhostNGram.checkLocal c4897M c4897S 1) c4897tr.values = true := by
  decide +kernel
theorem c4897t_closed : every (GhostNGram.checkLocal c4897M c4897S 1) c4897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4897tl c4897tr (by decide +kernel) c4897tl_closed c4897tr_closed
noncomputable def c4897 : VerifiedNonhalting4 := ⟨c4897M,
  GhostNGram.check_neverHalts c4897M c4897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4897t_closed)⟩
noncomputable def c4898M : Machine 4 := unpackMachine4 1061499477
noncomputable def c4898tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4eec6522c0000518f99c04ee01d22c2775800999c0000000060173b800018004ee0001630000006f99c
noncomputable def c4898tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbae6000e974000319464d000148d193413b8e8c62d0000000c804000328c20100011a30806775807464d
noncomputable def c4898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84777584816) c4898tll c4898tlr
noncomputable def c4898tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf1a31e4c0038e8c793000eca31e4eeb380004830026ca32ef8009c68cbbe000e000de4c0098003bbe00014610e0aeb98000ba69dd60000e080098e91a5d0026ca46974009c691a5d00000190e080098e8cbbe
noncomputable def c4898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2635647581) c4898tl c4898tr
noncomputable def c4898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa468c65003a469165223a46346328c1d1946300018000), (unpackWindows 5 3 5 0x277bae6004e7758000), c4898t⟩
theorem c4898tll_closed : every (GhostNGram.checkLocal c4898M c4898S 2) c4898tll.values = true := by
  decide +kernel
theorem c4898tlr_closed : every (GhostNGram.checkLocal c4898M c4898S 2) c4898tlr.values = true := by
  decide +kernel
theorem c4898tl_closed : every (GhostNGram.checkLocal c4898M c4898S 2) c4898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84777584816) c4898tll c4898tlr (by decide +kernel) c4898tll_closed c4898tlr_closed
theorem c4898tr_closed : every (GhostNGram.checkLocal c4898M c4898S 2) c4898tr.values = true := by
  decide +kernel
theorem c4898t_closed : every (GhostNGram.checkLocal c4898M c4898S 2) c4898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2635647581) c4898tl c4898tr (by decide +kernel) c4898tl_closed c4898tr_closed
noncomputable def c4898 : VerifiedNonhalting4 := ⟨c4898M,
  GhostNGram.check_neverHalts c4898M c4898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4898t_closed)⟩
noncomputable def c4899M : Machine 4 := unpackMachine4 1061507477
noncomputable def c4899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3337ccdfff3cfc0ff00c1f0f0ff0ffc0cf000c3c30f3c0cfc
noncomputable def c4899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3fffbcfe3ffbc33fcf833e3cf8332ff37c32f0f8cfe
noncomputable def c4899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4899tl c4899tr
noncomputable def c4899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4899t⟩
theorem c4899tl_closed : every (GhostNGram.checkLocal c4899M c4899S 1) c4899tl.values = true := by
  decide +kernel
theorem c4899tr_closed : every (GhostNGram.checkLocal c4899M c4899S 1) c4899tr.values = true := by
  decide +kernel
theorem c4899t_closed : every (GhostNGram.checkLocal c4899M c4899S 1) c4899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4899tl c4899tr (by decide +kernel) c4899tl_closed c4899tr_closed
noncomputable def c4899 : VerifiedNonhalting4 := ⟨c4899M,
  GhostNGram.check_neverHalts c4899M c4899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4899t_closed)⟩
noncomputable def c4900M : Machine 4 := unpackMachine4 1061531477
noncomputable def c4900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf333fbc330ccbcfdf0cbc3e0307cfc0ff3c3c00c3c3033f0cfd
noncomputable def c4900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4900t⟩
theorem c4900t_closed : every (GhostNGram.checkLocal c4900M c4900S 1) c4900t.values = true := by
  decide +kernel
noncomputable def c4900 : VerifiedNonhalting4 := ⟨c4900M,
  GhostNGram.check_neverHalts c4900M c4900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4900t_closed)⟩
noncomputable def c4901M : Machine 4 := unpackMachine4 1061539477
noncomputable def c4901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0ff3c010304cfc00c3c30f0f3cfc
noncomputable def c4901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cccfef0ccc3ef3f7c320ccbc3e
noncomputable def c4901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4901tl c4901tr
noncomputable def c4901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4901t⟩
theorem c4901tl_closed : every (GhostNGram.checkLocal c4901M c4901S 1) c4901tl.values = true := by
  decide +kernel
theorem c4901tr_closed : every (GhostNGram.checkLocal c4901M c4901S 1) c4901tr.values = true := by
  decide +kernel
theorem c4901t_closed : every (GhostNGram.checkLocal c4901M c4901S 1) c4901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4901tl c4901tr (by decide +kernel) c4901tl_closed c4901tr_closed
noncomputable def c4901 : VerifiedNonhalting4 := ⟨c4901M,
  GhostNGram.check_neverHalts c4901M c4901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4901t_closed)⟩
noncomputable def c4902M : Machine 4 := unpackMachine4 1061547477
noncomputable def c4902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf333fbc330ccbcfdf0cbc3e0307cfc0ff3c3c00c3c3033f0cfd
noncomputable def c4902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4902t⟩
theorem c4902t_closed : every (GhostNGram.checkLocal c4902M c4902S 1) c4902t.values = true := by
  decide +kernel
noncomputable def c4902 : VerifiedNonhalting4 := ⟨c4902M,
  GhostNGram.check_neverHalts c4902M c4902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4902t_closed)⟩
noncomputable def c4903M : Machine 4 := unpackMachine4 1061571477
noncomputable def c4903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c4903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfcfef0cfc3ef3f7c320cc8cfe
noncomputable def c4903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4903tl c4903tr
noncomputable def c4903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4903t⟩
theorem c4903tl_closed : every (GhostNGram.checkLocal c4903M c4903S 1) c4903tl.values = true := by
  decide +kernel
theorem c4903tr_closed : every (GhostNGram.checkLocal c4903M c4903S 1) c4903tr.values = true := by
  decide +kernel
theorem c4903t_closed : every (GhostNGram.checkLocal c4903M c4903S 1) c4903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4903tl c4903tr (by decide +kernel) c4903tl_closed c4903tr_closed
noncomputable def c4903 : VerifiedNonhalting4 := ⟨c4903M,
  GhostNGram.check_neverHalts c4903M c4903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4903t_closed)⟩
noncomputable def c4904M : Machine 4 := unpackMachine4 1061579477
noncomputable def c4904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03043c133f7cfc0ff3c3c00c3c3033f3ffc
noncomputable def c4904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccffefffbc33f0f8cfefff7c320ccbcfe
noncomputable def c4904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4904tl c4904tr
noncomputable def c4904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4904t⟩
theorem c4904tl_closed : every (GhostNGram.checkLocal c4904M c4904S 1) c4904tl.values = true := by
  decide +kernel
theorem c4904tr_closed : every (GhostNGram.checkLocal c4904M c4904S 1) c4904tr.values = true := by
  decide +kernel
theorem c4904t_closed : every (GhostNGram.checkLocal c4904M c4904S 1) c4904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4904tl c4904tr (by decide +kernel) c4904tl_closed c4904tr_closed
noncomputable def c4904 : VerifiedNonhalting4 := ⟨c4904M,
  GhostNGram.check_neverHalts c4904M c4904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4904t_closed)⟩
noncomputable def c4905M : Machine 4 := unpackMachine4 1061587477
noncomputable def c4905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0ff00c133f4cfc00c3c30f0f3cfc
noncomputable def c4905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfffef0cc3fe0ccbc3e33f8ffe
noncomputable def c4905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4905tl c4905tr
noncomputable def c4905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4905t⟩
theorem c4905tl_closed : every (GhostNGram.checkLocal c4905M c4905S 1) c4905tl.values = true := by
  decide +kernel
theorem c4905tr_closed : every (GhostNGram.checkLocal c4905M c4905S 1) c4905tr.values = true := by
  decide +kernel
theorem c4905t_closed : every (GhostNGram.checkLocal c4905M c4905S 1) c4905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4905tl c4905tr (by decide +kernel) c4905tl_closed c4905tr_closed
noncomputable def c4905 : VerifiedNonhalting4 := ⟨c4905M,
  GhostNGram.check_neverHalts c4905M c4905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4905t_closed)⟩
noncomputable def c4906M : Machine 4 := unpackMachine4 1064651477
noncomputable def c4906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe33ccf3e0cc833efcf8cc1f3043fc00c30300307c0d
noncomputable def c4906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4906t⟩
theorem c4906t_closed : every (GhostNGram.checkLocal c4906M c4906S 1) c4906t.values = true := by
  decide +kernel
noncomputable def c4906 : VerifiedNonhalting4 := ⟨c4906M,
  GhostNGram.check_neverHalts c4906M c4906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4906t_closed)⟩
noncomputable def c4907M : Machine 4 := unpackMachine4 1064667477
noncomputable def c4907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c1f037ffcf0040c10ff33fc00c00fcc3f0ffc
noncomputable def c4907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cccfef3f8c33fcc8c3e0ccb3323ccbc3e
noncomputable def c4907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4907tl c4907tr
noncomputable def c4907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4907t⟩
theorem c4907tl_closed : every (GhostNGram.checkLocal c4907M c4907S 1) c4907tl.values = true := by
  decide +kernel
theorem c4907tr_closed : every (GhostNGram.checkLocal c4907M c4907S 1) c4907tr.values = true := by
  decide +kernel
theorem c4907t_closed : every (GhostNGram.checkLocal c4907M c4907S 1) c4907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4907tl c4907tr (by decide +kernel) c4907tl_closed c4907tr_closed
noncomputable def c4907 : VerifiedNonhalting4 := ⟨c4907M,
  GhostNGram.check_neverHalts c4907M c4907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4907t_closed)⟩
noncomputable def c4908M : Machine 4 := unpackMachine4 1064691477
noncomputable def c4908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cccfef0ccc3ef0c8332f0f80c10ff3c0133f003030f3c3cf3f3c0d
noncomputable def c4908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4908t⟩
theorem c4908t_closed : every (GhostNGram.checkLocal c4908M c4908S 1) c4908t.values = true := by
  decide +kernel
noncomputable def c4908 : VerifiedNonhalting4 := ⟨c4908M,
  GhostNGram.check_neverHalts c4908M c4908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4908t_closed)⟩
noncomputable def c4909M : Machine 4 := unpackMachine4 1064731477
noncomputable def c4909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0ff3c010304cfc00c3c30f0f3cfc
noncomputable def c4909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cccfef0ccc3ef3f7c320ccbc3e
noncomputable def c4909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4909tl c4909tr
noncomputable def c4909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4909t⟩
theorem c4909tl_closed : every (GhostNGram.checkLocal c4909M c4909S 1) c4909tl.values = true := by
  decide +kernel
theorem c4909tr_closed : every (GhostNGram.checkLocal c4909M c4909S 1) c4909tr.values = true := by
  decide +kernel
theorem c4909t_closed : every (GhostNGram.checkLocal c4909M c4909S 1) c4909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4909tl c4909tr (by decide +kernel) c4909tl_closed c4909tr_closed
noncomputable def c4909 : VerifiedNonhalting4 := ⟨c4909M,
  GhostNGram.check_neverHalts c4909M c4909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4909t_closed)⟩
noncomputable def c4910M : Machine 4 := unpackMachine4 1064747477
noncomputable def c4910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3f0f833230f8cfef0f7c010307cfc00c0cfc0ff3c32
noncomputable def c4910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4910t⟩
theorem c4910t_closed : every (GhostNGram.checkLocal c4910M c4910S 1) c4910t.values = true := by
  decide +kernel
noncomputable def c4910 : VerifiedNonhalting4 := ⟨c4910M,
  GhostNGram.check_neverHalts c4910M c4910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4910t_closed)⟩
noncomputable def c4911M : Machine 4 := unpackMachine4 1064755477
noncomputable def c4911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfc3e0cc8c3e33fbc010307cfc00c0cfc0ff3c3d
noncomputable def c4911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4911t⟩
theorem c4911t_closed : every (GhostNGram.checkLocal c4911M c4911S 1) c4911t.values = true := by
  decide +kernel
noncomputable def c4911 : VerifiedNonhalting4 := ⟨c4911M,
  GhostNGram.check_neverHalts c4911M c4911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4911t_closed)⟩
noncomputable def c4912M : Machine 4 := unpackMachine4 1067843477
noncomputable def c4912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cc332f0f8cfe0ff00c100c0cfcf3f3c32
noncomputable def c4912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4912t⟩
theorem c4912t_closed : every (GhostNGram.checkLocal c4912M c4912S 1) c4912t.values = true := by
  decide +kernel
noncomputable def c4912 : VerifiedNonhalting4 := ⟨c4912M,
  GhostNGram.check_neverHalts c4912M c4912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4912t_closed)⟩
noncomputable def c4913M : Machine 4 := unpackMachine4 3631043477
noncomputable def c4913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f33f8332f0fbc3330cb0010307cfc00c0cfc0ff3c32
noncomputable def c4913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4913t⟩
theorem c4913t_closed : every (GhostNGram.checkLocal c4913M c4913S 1) c4913t.values = true := by
  decide +kernel
noncomputable def c4913 : VerifiedNonhalting4 := ⟨c4913M,
  GhostNGram.check_neverHalts c4913M c4913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4913t_closed)⟩
noncomputable def c4914M : Machine 4 := unpackMachine4 12591043477
noncomputable def c4914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330cc8cfe3ff80c100c00f00ff03c1
noncomputable def c4914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f3fcc00f303cf0f
noncomputable def c4914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4914tl c4914tr
noncomputable def c4914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4914t⟩
theorem c4914tl_closed : every (GhostNGram.checkLocal c4914M c4914S 1) c4914tl.values = true := by
  decide +kernel
theorem c4914tr_closed : every (GhostNGram.checkLocal c4914M c4914S 1) c4914tr.values = true := by
  decide +kernel
theorem c4914t_closed : every (GhostNGram.checkLocal c4914M c4914S 1) c4914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4914tl c4914tr (by decide +kernel) c4914tl_closed c4914tr_closed
noncomputable def c4914 : VerifiedNonhalting4 := ⟨c4914M,
  GhostNGram.check_neverHalts c4914M c4914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4914t_closed)⟩
noncomputable def c4915M : Machine 4 := unpackMachine4 16431043477
noncomputable def c4915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0fccfe30fbc3ef0cfc010307cfc00c0cfc0ff0332
noncomputable def c4915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4915t⟩
theorem c4915t_closed : every (GhostNGram.checkLocal c4915M c4915S 1) c4915t.values = true := by
  decide +kernel
noncomputable def c4915 : VerifiedNonhalting4 := ⟨c4915M,
  GhostNGram.check_neverHalts c4915M c4915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4915t_closed)⟩
noncomputable def c4916M : Machine 4 := unpackMachine4 25391043477
noncomputable def c4916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff833233f80c100c03f00ff03c1
noncomputable def c4916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fccff3f0ffcff
noncomputable def c4916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4916tl c4916tr
noncomputable def c4916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4916t⟩
theorem c4916tl_closed : every (GhostNGram.checkLocal c4916M c4916S 1) c4916tl.values = true := by
  decide +kernel
theorem c4916tr_closed : every (GhostNGram.checkLocal c4916M c4916S 1) c4916tr.values = true := by
  decide +kernel
theorem c4916t_closed : every (GhostNGram.checkLocal c4916M c4916S 1) c4916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4916tl c4916tr (by decide +kernel) c4916tl_closed c4916tr_closed
noncomputable def c4916 : VerifiedNonhalting4 := ⟨c4916M,
  GhostNGram.check_neverHalts c4916M c4916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4916t_closed)⟩
noncomputable def c4917M : Machine 4 := unpackMachine4 1080651477
noncomputable def c4917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdc304ffc03040cd0ff30fc33f303c00c003c03f33fc
noncomputable def c4917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfcfef0f8cfef0cf3323cc8c32cf34fcd0cc8c3e
noncomputable def c4917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4917tl c4917tr
noncomputable def c4917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4917t⟩
theorem c4917tl_closed : every (GhostNGram.checkLocal c4917M c4917S 1) c4917tl.values = true := by
  decide +kernel
theorem c4917tr_closed : every (GhostNGram.checkLocal c4917M c4917S 1) c4917tr.values = true := by
  decide +kernel
theorem c4917t_closed : every (GhostNGram.checkLocal c4917M c4917S 1) c4917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4917tl c4917tr (by decide +kernel) c4917tl_closed c4917tr_closed
noncomputable def c4917 : VerifiedNonhalting4 := ⟨c4917M,
  GhostNGram.check_neverHalts c4917M c4917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4917t_closed)⟩
noncomputable def c4918M : Machine 4 := unpackMachine4 1080731477
noncomputable def c4918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf333fbc330cc83fdf0cbc3e33f43fc0304cfc00c3c3cf3f3cfd
noncomputable def c4918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4918t⟩
theorem c4918t_closed : every (GhostNGram.checkLocal c4918M c4918S 1) c4918t.values = true := by
  decide +kernel
noncomputable def c4918 : VerifiedNonhalting4 := ⟨c4918M,
  GhostNGram.check_neverHalts c4918M c4918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4918t_closed)⟩
noncomputable def c4919M : Machine 4 := unpackMachine4 6203843477
noncomputable def c4919tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffcf3ff3c3fc03ff30ffc00ff303fc000c000f0c03c0c3fc
noncomputable def c4919tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332c0ccb03c130f07c3c10030700c1cfff0fffcffff003c1
noncomputable def c4919tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c4919tlll c4919tllr
noncomputable def c4919tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff2c3fcb3f323fccbff3233ccbcf32f0cc80f32c3cc83f32
noncomputable def c4919tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ffb30fe00ffb03fe3ffcbfff2f3fc83ff2cffc830fe
noncomputable def c4919tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c4919tlrl c4919tlrr
noncomputable def c4919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c4919tll c4919tlr
noncomputable def c4919trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffe3fff8cffef3ff83ffefcff80ffe0cffb33fe3cffb0ffe
noncomputable def c4919trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcff3f30ffcf3ff30cfcf33f3000cc30f3cc3ccf3f3
noncomputable def c4919trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c4919trll c4919trlr
noncomputable def c4919trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cf0cf3c03cfc0f3cc3cfc033cc0cf0003f000f0033fc0cf
noncomputable def c4919trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3cf3ff3cf03f3fcfcf
noncomputable def c4919trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209871) c4919trrl c4919trrr
noncomputable def c4919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c4919trl c4919trr
noncomputable def c4919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c4919tl c4919tr
noncomputable def c4919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4919t⟩
theorem c4919tlll_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919tlll.values = true := by
  decide +kernel
theorem c4919tllr_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919tllr.values = true := by
  decide +kernel
theorem c4919tll_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c4919tlll c4919tllr (by decide +kernel) c4919tlll_closed c4919tllr_closed
theorem c4919tlrl_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919tlrl.values = true := by
  decide +kernel
theorem c4919tlrr_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919tlrr.values = true := by
  decide +kernel
theorem c4919tlr_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c4919tlrl c4919tlrr (by decide +kernel) c4919tlrl_closed c4919tlrr_closed
theorem c4919tl_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c4919tll c4919tlr (by decide +kernel) c4919tll_closed c4919tlr_closed
theorem c4919trll_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919trll.values = true := by
  decide +kernel
theorem c4919trlr_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919trlr.values = true := by
  decide +kernel
theorem c4919trl_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c4919trll c4919trlr (by decide +kernel) c4919trll_closed c4919trlr_closed
theorem c4919trrl_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919trrl.values = true := by
  decide +kernel
theorem c4919trrr_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919trrr.values = true := by
  decide +kernel
theorem c4919trr_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209871) c4919trrl c4919trrr (by decide +kernel) c4919trrl_closed c4919trrr_closed
theorem c4919tr_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c4919trl c4919trr (by decide +kernel) c4919trl_closed c4919trr_closed
theorem c4919t_closed : every (GhostNGram.checkLocal c4919M c4919S 2) c4919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c4919tl c4919tr (by decide +kernel) c4919tl_closed c4919tr_closed
noncomputable def c4919 : VerifiedNonhalting4 := ⟨c4919M,
  GhostNGram.check_neverHalts c4919M c4919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4919t_closed)⟩
noncomputable def c4920M : Machine 4 := unpackMachine4 15163843477
noncomputable def c4920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c1f0c8332f3f03fc00c3c3c33f3ffc
noncomputable def c4920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff3ffbffe33fbcfe0ffbc33
noncomputable def c4920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4920tl c4920tr
noncomputable def c4920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4920t⟩
theorem c4920tl_closed : every (GhostNGram.checkLocal c4920M c4920S 1) c4920tl.values = true := by
  decide +kernel
theorem c4920tr_closed : every (GhostNGram.checkLocal c4920M c4920S 1) c4920tr.values = true := by
  decide +kernel
theorem c4920t_closed : every (GhostNGram.checkLocal c4920M c4920S 1) c4920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4920tl c4920tr (by decide +kernel) c4920tl_closed c4920tr_closed
noncomputable def c4920 : VerifiedNonhalting4 := ⟨c4920M,
  GhostNGram.check_neverHalts c4920M c4920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4920t_closed)⟩
noncomputable def c4921M : Machine 4 := unpackMachine4 2367043477
noncomputable def c4921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb332c304ffc0304c320ff30fc33f303c00c003c03f33fc
noncomputable def c4921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3fc3333cccfe30fbc3ef3fbcf3
noncomputable def c4921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4921tl c4921tr
noncomputable def c4921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4921t⟩
theorem c4921tl_closed : every (GhostNGram.checkLocal c4921M c4921S 1) c4921tl.values = true := by
  decide +kernel
theorem c4921tr_closed : every (GhostNGram.checkLocal c4921M c4921S 1) c4921tr.values = true := by
  decide +kernel
theorem c4921t_closed : every (GhostNGram.checkLocal c4921M c4921S 1) c4921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4921tl c4921tr (by decide +kernel) c4921tl_closed c4921tr_closed
noncomputable def c4921 : VerifiedNonhalting4 := ⟨c4921M,
  GhostNGram.check_neverHalts c4921M c4921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4921t_closed)⟩
noncomputable def c4922M : Machine 4 := unpackMachine4 15167043477
noncomputable def c4922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcfff0cfc3e33f8cf3f0c83fc0304cfc00c3c3cf3f0332
noncomputable def c4922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4922t⟩
theorem c4922t_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922t.values = true := by
  decide +kernel
noncomputable def c4922 : VerifiedNonhalting4 := ⟨c4922M,
  GhostNGram.check_neverHalts c4922M c4922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4922t_closed)⟩
noncomputable def c4923M : Machine 4 := unpackMachine4 2319043497
noncomputable def c4923tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff0c03c303f003fc30fc00ff0000c0c03000fc0cff0
noncomputable def c4923tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf320ff073fc100ccb30c133ff000c10c3040fc1
noncomputable def c4923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c4923tll c4923tlr
noncomputable def c4923trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc30f300fcf03f3cc0cc00f330c380f0e33c3b00f3
noncomputable def c4923trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c30cfc3fcc3ff3cc03f30cf
noncomputable def c4923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c4923trl c4923trr
noncomputable def c4923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c4923tl c4923tr
noncomputable def c4923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c4923t⟩
theorem c4923tll_closed : every (GhostNGram.checkLocal c4923M c4923S 2) c4923tll.values = true := by
  decide +kernel
theorem c4923tlr_closed : every (GhostNGram.checkLocal c4923M c4923S 2) c4923tlr.values = true := by
  decide +kernel
theorem c4923tl_closed : every (GhostNGram.checkLocal c4923M c4923S 2) c4923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c4923tll c4923tlr (by decide +kernel) c4923tll_closed c4923tlr_closed
theorem c4923trl_closed : every (GhostNGram.checkLocal c4923M c4923S 2) c4923trl.values = true := by
  decide +kernel
theorem c4923trr_closed : every (GhostNGram.checkLocal c4923M c4923S 2) c4923trr.values = true := by
  decide +kernel
theorem c4923tr_closed : every (GhostNGram.checkLocal c4923M c4923S 2) c4923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c4923trl c4923trr (by decide +kernel) c4923trl_closed c4923trr_closed
theorem c4923t_closed : every (GhostNGram.checkLocal c4923M c4923S 2) c4923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c4923tl c4923tr (by decide +kernel) c4923tl_closed c4923tr_closed
noncomputable def c4923 : VerifiedNonhalting4 := ⟨c4923M,
  GhostNGram.check_neverHalts c4923M c4923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4923t_closed)⟩
noncomputable def c4924M : Machine 4 := unpackMachine4 2328643497
noncomputable def c4924tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333f000fc303f0c33c300f0cc3c33cf0c3f0303c0ccf030cc00030300c0cc3033cc0cff0
noncomputable def c4924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0433c1ccf043cc10c30730c1cf3073c01030043c010c004c3fc33ff00001cc00400c1
noncomputable def c4924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c4924tll c4924tlr
noncomputable def c4924trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3cf3f330c3cf3c33cc0cc3c33ccccccf0e30c380f0e30038003200cc8000e00c383033
noncomputable def c4924trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcf33f33cfcc33f3f0f0c33c3ccfcf03f300f0f03f3ff3cf3cf33f30c03f330f
noncomputable def c4924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c4924trl c4924trr
noncomputable def c4924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c4924tl c4924tr
noncomputable def c4924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c4924t⟩
theorem c4924tll_closed : every (GhostNGram.checkLocal c4924M c4924S 2) c4924tll.values = true := by
  decide +kernel
theorem c4924tlr_closed : every (GhostNGram.checkLocal c4924M c4924S 2) c4924tlr.values = true := by
  decide +kernel
theorem c4924tl_closed : every (GhostNGram.checkLocal c4924M c4924S 2) c4924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c4924tll c4924tlr (by decide +kernel) c4924tll_closed c4924tlr_closed
theorem c4924trl_closed : every (GhostNGram.checkLocal c4924M c4924S 2) c4924trl.values = true := by
  decide +kernel
theorem c4924trr_closed : every (GhostNGram.checkLocal c4924M c4924S 2) c4924trr.values = true := by
  decide +kernel
theorem c4924tr_closed : every (GhostNGram.checkLocal c4924M c4924S 2) c4924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c4924trl c4924trr (by decide +kernel) c4924trl_closed c4924trr_closed
theorem c4924t_closed : every (GhostNGram.checkLocal c4924M c4924S 2) c4924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c4924tl c4924tr (by decide +kernel) c4924tl_closed c4924tr_closed
noncomputable def c4924 : VerifiedNonhalting4 := ⟨c4924M,
  GhostNGram.check_neverHalts c4924M c4924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4924t_closed)⟩
noncomputable def c4925M : Machine 4 := unpackMachine4 2335043497
noncomputable def c4925tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f0cf3c003f0cc3c33fc0c03c30cf0ccf0003c0c0f030cc00030300c0cc3033cc0c3f0
noncomputable def c4925tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3320ff073fc10cf073cc100f0733c1cc30400c10c3040ffc00ff0c3fc33ff03cc1
noncomputable def c4925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52476) c4925tll c4925tlr
noncomputable def c4925trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfcf3cf30cfcf30f3cfccc30f30f3cf3c33030cc3c3333c38030e30c380f0ecc0cf3333
noncomputable def c4925trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcf33f30cf0f33c33cfcfc3f3c0fccc3f300fcffcc300f0f03c30cf
noncomputable def c4925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c4925trl c4925trr
noncomputable def c4925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c4925tl c4925tr
noncomputable def c4925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c4925t⟩
theorem c4925tll_closed : every (GhostNGram.checkLocal c4925M c4925S 2) c4925tll.values = true := by
  decide +kernel
theorem c4925tlr_closed : every (GhostNGram.checkLocal c4925M c4925S 2) c4925tlr.values = true := by
  decide +kernel
theorem c4925tl_closed : every (GhostNGram.checkLocal c4925M c4925S 2) c4925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52476) c4925tll c4925tlr (by decide +kernel) c4925tll_closed c4925tlr_closed
theorem c4925trl_closed : every (GhostNGram.checkLocal c4925M c4925S 2) c4925trl.values = true := by
  decide +kernel
theorem c4925trr_closed : every (GhostNGram.checkLocal c4925M c4925S 2) c4925trr.values = true := by
  decide +kernel
theorem c4925tr_closed : every (GhostNGram.checkLocal c4925M c4925S 2) c4925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c4925trl c4925trr (by decide +kernel) c4925trl_closed c4925trr_closed
theorem c4925t_closed : every (GhostNGram.checkLocal c4925M c4925S 2) c4925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c4925tl c4925tr (by decide +kernel) c4925tl_closed c4925tr_closed
noncomputable def c4925 : VerifiedNonhalting4 := ⟨c4925M,
  GhostNGram.check_neverHalts c4925M c4925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4925t_closed)⟩
noncomputable def c4926M : Machine 4 := unpackMachine4 2360643497
noncomputable def c4926tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc1cf30730c10030430c103304c0fc00ff0c03c000c0c03030cf0c3fc
noncomputable def c4926tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccfcc03c30cfcc33f30f30f3cf303300cf8c33e0c3cf3cf3
noncomputable def c4926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c4926tl c4926tr
noncomputable def c4926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c4926t⟩
theorem c4926tl_closed : every (GhostNGram.checkLocal c4926M c4926S 2) c4926tl.values = true := by
  decide +kernel
theorem c4926tr_closed : every (GhostNGram.checkLocal c4926M c4926S 2) c4926tr.values = true := by
  decide +kernel
theorem c4926t_closed : every (GhostNGram.checkLocal c4926M c4926S 2) c4926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c4926tl c4926tr (by decide +kernel) c4926tl_closed c4926tr_closed
noncomputable def c4926 : VerifiedNonhalting4 := ⟨c4926M,
  GhostNGram.check_neverHalts c4926M c4926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4926t_closed)⟩
noncomputable def c4927M : Machine 4 := unpackMachine4 2367043497
noncomputable def c4927tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f0ccfc300f0c33c33cf003f030fc0c0f0000c0c030333c0cff0
noncomputable def c4927tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff040332ccf040fc10ff0430c1cc304cffc30ff00ffc0030433c1
noncomputable def c4927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c4927tll c4927tlr
noncomputable def c4927trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcf33f3033cc3cf3cf3cf30330c3cc0f3e00cf8c33e33cfb30f3
noncomputable def c4927trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfcf33c33cfccf3c30cfcc33f330fcffcf300fcfc3c3ccf
noncomputable def c4927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c4927trl c4927trr
noncomputable def c4927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c4927tl c4927tr
noncomputable def c4927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c4927t⟩
theorem c4927tll_closed : every (GhostNGram.checkLocal c4927M c4927S 2) c4927tll.values = true := by
  decide +kernel
theorem c4927tlr_closed : every (GhostNGram.checkLocal c4927M c4927S 2) c4927tlr.values = true := by
  decide +kernel
theorem c4927tl_closed : every (GhostNGram.checkLocal c4927M c4927S 2) c4927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c4927tll c4927tlr (by decide +kernel) c4927tll_closed c4927tlr_closed
theorem c4927trl_closed : every (GhostNGram.checkLocal c4927M c4927S 2) c4927trl.values = true := by
  decide +kernel
theorem c4927trr_closed : every (GhostNGram.checkLocal c4927M c4927S 2) c4927trr.values = true := by
  decide +kernel
theorem c4927tr_closed : every (GhostNGram.checkLocal c4927M c4927S 2) c4927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c4927trl c4927trr (by decide +kernel) c4927trl_closed c4927trr_closed
theorem c4927t_closed : every (GhostNGram.checkLocal c4927M c4927S 2) c4927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c4927tl c4927tr (by decide +kernel) c4927tl_closed c4927tr_closed
noncomputable def c4927 : VerifiedNonhalting4 := ⟨c4927M,
  GhostNGram.check_neverHalts c4927M c4927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4927t_closed)⟩
noncomputable def c4928M : Machine 4 := unpackMachine4 3586251497
noncomputable def c4928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcf3333ff32ccc8f3233cf00d03070c13ff00300ff33fcfff0332
noncomputable def c4928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4928t⟩
theorem c4928t_closed : every (GhostNGram.checkLocal c4928M c4928S 1) c4928t.values = true := by
  decide +kernel
noncomputable def c4928 : VerifiedNonhalting4 := ⟨c4928M,
  GhostNGram.check_neverHalts c4928M c4928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4928t_closed)⟩
noncomputable def c4929M : Machine 4 := unpackMachine4 3586267497
noncomputable def c4929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0340320307ffcc0070c1cff3cfc0ff30fc00c00fc33f0ffc
noncomputable def c4929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f33cfcf3f03ff3230cf332f0c83323ccbc33
noncomputable def c4929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4929tl c4929tr
noncomputable def c4929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4929t⟩
theorem c4929tl_closed : every (GhostNGram.checkLocal c4929M c4929S 1) c4929tl.values = true := by
  decide +kernel
theorem c4929tr_closed : every (GhostNGram.checkLocal c4929M c4929S 1) c4929tr.values = true := by
  decide +kernel
theorem c4929t_closed : every (GhostNGram.checkLocal c4929M c4929S 1) c4929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4929tl c4929tr (by decide +kernel) c4929tl_closed c4929tr_closed
noncomputable def c4929 : VerifiedNonhalting4 := ⟨c4929M,
  GhostNGram.check_neverHalts c4929M c4929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4929t_closed)⟩
noncomputable def c4930M : Machine 4 := unpackMachine4 3586291497
noncomputable def c4930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333f30d03343320ff00c100c0c300cc300d
noncomputable def c4930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4930t⟩
theorem c4930t_closed : every (GhostNGram.checkLocal c4930M c4930S 1) c4930t.values = true := by
  decide +kernel
noncomputable def c4930 : VerifiedNonhalting4 := ⟨c4930M,
  GhostNGram.check_neverHalts c4930M c4930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4930t_closed)⟩
noncomputable def c4931M : Machine 4 := unpackMachine4 3586315497
noncomputable def c4931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370010307cfc00c00fc33f03fc
noncomputable def c4931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ff03fc33f0c833230cccf3
noncomputable def c4931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4931tl c4931tr
noncomputable def c4931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4931t⟩
theorem c4931tl_closed : every (GhostNGram.checkLocal c4931M c4931S 1) c4931tl.values = true := by
  decide +kernel
theorem c4931tr_closed : every (GhostNGram.checkLocal c4931M c4931S 1) c4931tr.values = true := by
  decide +kernel
theorem c4931t_closed : every (GhostNGram.checkLocal c4931M c4931S 1) c4931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4931tl c4931tr (by decide +kernel) c4931tl_closed c4931tr_closed
noncomputable def c4931 : VerifiedNonhalting4 := ⟨c4931M,
  GhostNGram.check_neverHalts c4931M c4931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4931t_closed)⟩
noncomputable def c4932M : Machine 4 := unpackMachine4 3586347497
noncomputable def c4932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c1c0f7ffcc0040c10ff33fc00c0cfcf3f0ffc
noncomputable def c4932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3cfc0f3ccbf32f0c8332cccbc33
noncomputable def c4932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4932tl c4932tr
noncomputable def c4932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4932t⟩
theorem c4932tl_closed : every (GhostNGram.checkLocal c4932M c4932S 1) c4932tl.values = true := by
  decide +kernel
theorem c4932tr_closed : every (GhostNGram.checkLocal c4932M c4932S 1) c4932tr.values = true := by
  decide +kernel
theorem c4932t_closed : every (GhostNGram.checkLocal c4932M c4932S 1) c4932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4932tl c4932tr (by decide +kernel) c4932tl_closed c4932tr_closed
noncomputable def c4932 : VerifiedNonhalting4 := ⟨c4932M,
  GhostNGram.check_neverHalts c4932M c4932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4932t_closed)⟩
noncomputable def c4933M : Machine 4 := unpackMachine4 3586371497
noncomputable def c4933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333c3320ff73fd33cf03d03043c13fc003033c03f00ff30fd
noncomputable def c4933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4933t⟩
theorem c4933t_closed : every (GhostNGram.checkLocal c4933M c4933S 1) c4933t.values = true := by
  decide +kernel
noncomputable def c4933 : VerifiedNonhalting4 := ⟨c4933M,
  GhostNGram.check_neverHalts c4933M c4933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4933t_closed)⟩
noncomputable def c4934M : Machine 4 := unpackMachine4 3586395497
noncomputable def c4934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cc8cf303040300ff303d
noncomputable def c4934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4934t⟩
theorem c4934t_closed : every (GhostNGram.checkLocal c4934M c4934S 1) c4934t.values = true := by
  decide +kernel
noncomputable def c4934 : VerifiedNonhalting4 := ⟨c4934M,
  GhostNGram.check_neverHalts c4934M c4934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4934t_closed)⟩
noncomputable def c4935M : Machine 4 := unpackMachine4 4872643497
noncomputable def c4935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100cbffc00040c10ff33fc00c00fcc3f0ffc
noncomputable def c4935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3ccc0ffccb00e0ccb3323cc8c33
noncomputable def c4935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4935tl c4935tr
noncomputable def c4935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4935t⟩
theorem c4935tl_closed : every (GhostNGram.checkLocal c4935M c4935S 1) c4935tl.values = true := by
  decide +kernel
theorem c4935tr_closed : every (GhostNGram.checkLocal c4935M c4935S 1) c4935tr.values = true := by
  decide +kernel
theorem c4935t_closed : every (GhostNGram.checkLocal c4935M c4935S 1) c4935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4935tl c4935tr (by decide +kernel) c4935tl_closed c4935tr_closed
noncomputable def c4935 : VerifiedNonhalting4 := ⟨c4935M,
  GhostNGram.check_neverHalts c4935M c4935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4935t_closed)⟩
noncomputable def c4936M : Machine 4 := unpackMachine4 4879043497
noncomputable def c4936tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x266f9b00000f9be27011b00099a8b46c00266a2d1b000989c00000000602cab000989c046c0026270000006f89c
noncomputable def c4936tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d1b3e6f8d4b46cf9be6c2cab3e6f8d4046cf9be352cab3e6f9b0046c99be6c2d1b266f9b00000f9be6c011b3e6f9b0
noncomputable def c4936tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3069599742384) c4936tlll c4936tllr
noncomputable def c4936tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2368cdf3c598d9537cf164008cdf3c5955a337cf1663688133c59000137cc8040088133c5955a204cf1655654df3c59
noncomputable def c4936tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x99e191811b3e78aaab46cf9e2aa811b000050eb46c0000e0800000643820000f990e0acab3e78aaa
noncomputable def c4936tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3069559440258) c4936tlrl c4936tlrr
noncomputable def c4936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c4936tll c4936tlr
noncomputable def c4936trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11b266f54eb46cf9e191acab000954eb2ac99bd53acab3e78646046c99e191ad1b26786460000f9e191811b3e78646
noncomputable def c4936trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf37cde4e3650000483000e000de4d5638000483b2acf9bd53811b3e6f54eb46cf9bd53a3638000483
noncomputable def c4936trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3099664512334) c4936trll c4936trlr
noncomputable def c4936trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1568cdf3b3f559537cecfe3654df3b3f002337cecfd5650133b3f55a20002c9e3688000b270022000ecfe3650133b3f
noncomputable def c4936trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8dab37cdf8e3664df37e355ab37cdf8c0064df37e3001804cdf8d56601337e38d9804cdf8d5664df37e3
noncomputable def c4936trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433314929471) c4936trrl c4936trrr
noncomputable def c4936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470220995367) c4936trl c4936trr
noncomputable def c4936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3069599778374) c4936tl c4936tr
noncomputable def c4936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x137cc099be6f4cde00240018000), (unpackWindows 9 3 5 0x5a36046d655a368aad100231b295650000), c4936t⟩
theorem c4936tlll_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936tlll.values = true := by
  decide +kernel
theorem c4936tllr_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936tllr.values = true := by
  decide +kernel
theorem c4936tll_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3069599742384) c4936tlll c4936tllr (by decide +kernel) c4936tlll_closed c4936tllr_closed
theorem c4936tlrl_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936tlrl.values = true := by
  decide +kernel
theorem c4936tlrr_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936tlrr.values = true := by
  decide +kernel
theorem c4936tlr_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3069559440258) c4936tlrl c4936tlrr (by decide +kernel) c4936tlrl_closed c4936tlrr_closed
theorem c4936tl_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c4936tll c4936tlr (by decide +kernel) c4936tll_closed c4936tlr_closed
theorem c4936trll_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936trll.values = true := by
  decide +kernel
theorem c4936trlr_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936trlr.values = true := by
  decide +kernel
theorem c4936trl_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3099664512334) c4936trll c4936trlr (by decide +kernel) c4936trll_closed c4936trlr_closed
theorem c4936trrl_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936trrl.values = true := by
  decide +kernel
theorem c4936trrr_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936trrr.values = true := by
  decide +kernel
theorem c4936trr_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433314929471) c4936trrl c4936trrr (by decide +kernel) c4936trrl_closed c4936trrr_closed
theorem c4936tr_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470220995367) c4936trl c4936trr (by decide +kernel) c4936trl_closed c4936trr_closed
theorem c4936t_closed : every (GhostNGram.checkLocal c4936M c4936S 2) c4936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3069599778374) c4936tl c4936tr (by decide +kernel) c4936tl_closed c4936tr_closed
noncomputable def c4936 : VerifiedNonhalting4 := ⟨c4936M,
  GhostNGram.check_neverHalts c4936M c4936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4936t_closed)⟩
noncomputable def c4937M : Machine 4 := unpackMachine4 4888643497
noncomputable def c4937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320c00730010030403fc000c000fc303f00001
noncomputable def c4937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0c3cc300fcc03c303300cc8000e3003b3033
noncomputable def c4937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4937tl c4937tr
noncomputable def c4937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c4937t⟩
theorem c4937tl_closed : every (GhostNGram.checkLocal c4937M c4937S 2) c4937tl.values = true := by
  decide +kernel
theorem c4937tr_closed : every (GhostNGram.checkLocal c4937M c4937S 2) c4937tr.values = true := by
  decide +kernel
theorem c4937t_closed : every (GhostNGram.checkLocal c4937M c4937S 2) c4937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4937tl c4937tr (by decide +kernel) c4937tl_closed c4937tr_closed
noncomputable def c4937 : VerifiedNonhalting4 := ⟨c4937M,
  GhostNGram.check_neverHalts c4937M c4937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4937t_closed)⟩
noncomputable def c4938M : Machine 4 := unpackMachine4 4895043497
noncomputable def c4938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3070323ff3ffc0307cfc0ff30fc00c00fc33f33fc
noncomputable def c4938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3ccc0ff03cc33f0cff32ccc8f32c038cf3
noncomputable def c4938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4938tl c4938tr
noncomputable def c4938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4938t⟩
theorem c4938tl_closed : every (GhostNGram.checkLocal c4938M c4938S 1) c4938tl.values = true := by
  decide +kernel
theorem c4938tr_closed : every (GhostNGram.checkLocal c4938M c4938S 1) c4938tr.values = true := by
  decide +kernel
theorem c4938t_closed : every (GhostNGram.checkLocal c4938M c4938S 1) c4938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4938tl c4938tr (by decide +kernel) c4938tl_closed c4938tr_closed
noncomputable def c4938 : VerifiedNonhalting4 := ⟨c4938M,
  GhostNGram.check_neverHalts c4938M c4938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4938t_closed)⟩
noncomputable def c4939M : Machine 4 := unpackMachine4 4904643497
noncomputable def c4939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33230040c1c304ffc00c03fccff3ffc
noncomputable def c4939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333f03e3ccbf3200f8cf3
noncomputable def c4939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4939tl c4939tr
noncomputable def c4939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4939t⟩
theorem c4939tl_closed : every (GhostNGram.checkLocal c4939M c4939S 1) c4939tl.values = true := by
  decide +kernel
theorem c4939tr_closed : every (GhostNGram.checkLocal c4939M c4939S 1) c4939tr.values = true := by
  decide +kernel
theorem c4939t_closed : every (GhostNGram.checkLocal c4939M c4939S 1) c4939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4939tl c4939tr (by decide +kernel) c4939tl_closed c4939tr_closed
noncomputable def c4939 : VerifiedNonhalting4 := ⟨c4939M,
  GhostNGram.check_neverHalts c4939M c4939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4939t_closed)⟩
noncomputable def c4940M : Machine 4 := unpackMachine4 4920643497
noncomputable def c4940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c33eccf8cf3330433200c03fc030703e
noncomputable def c4940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4940t⟩
theorem c4940t_closed : every (GhostNGram.checkLocal c4940M c4940S 1) c4940t.values = true := by
  decide +kernel
noncomputable def c4940 : VerifiedNonhalting4 := ⟨c4940M,
  GhostNGram.check_neverHalts c4940M c4940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4940t_closed)⟩
noncomputable def c4941M : Machine 4 := unpackMachine4 4927043497
noncomputable def c4941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc0f8cf303040300ff0332
noncomputable def c4941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4941t⟩
theorem c4941t_closed : every (GhostNGram.checkLocal c4941M c4941S 1) c4941t.values = true := by
  decide +kernel
noncomputable def c4941 : VerifiedNonhalting4 := ⟨c4941M,
  GhostNGram.check_neverHalts c4941M c4941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4941t_closed)⟩
noncomputable def c4942M : Machine 4 := unpackMachine4 6149443497
noncomputable def c4942tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff03f000c00f0c3c33f0
noncomputable def c4942tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8fc1c3043c1cf07fc1
noncomputable def c4942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4942tll c4942tlr
noncomputable def c4942trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccff3ffcc033cc38f0efc38cf3
noncomputable def c4942trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c4942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c4942trl c4942trr
noncomputable def c4942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c4942tl c4942tr
noncomputable def c4942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4942t⟩
theorem c4942tll_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942tll.values = true := by
  decide +kernel
theorem c4942tlr_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942tlr.values = true := by
  decide +kernel
theorem c4942tl_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4942tll c4942tlr (by decide +kernel) c4942tll_closed c4942tlr_closed
theorem c4942trl_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942trl.values = true := by
  decide +kernel
theorem c4942trr_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942trr.values = true := by
  decide +kernel
theorem c4942tr_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c4942trl c4942trr (by decide +kernel) c4942trl_closed c4942trr_closed
theorem c4942t_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c4942tl c4942tr (by decide +kernel) c4942tl_closed c4942tr_closed
noncomputable def c4942 : VerifiedNonhalting4 := ⟨c4942M,
  GhostNGram.check_neverHalts c4942M c4942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4942t_closed)⟩
noncomputable def c4943M : Machine 4 := unpackMachine4 6152643497
noncomputable def c4943tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13ff3ffc03043fc00c00f0c3c33fc
noncomputable def c4943tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38f32fcc8332cf04fc1ff07332
noncomputable def c4943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4943tll c4943tlr
noncomputable def c4943trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff3ffcccf33c3bf0e00cfcf3
noncomputable def c4943trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c4943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c4943trl c4943trr
noncomputable def c4943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c4943tl c4943tr
noncomputable def c4943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4943t⟩
theorem c4943tll_closed : every (GhostNGram.checkLocal c4943M c4943S 1) c4943tll.values = true := by
  decide +kernel
theorem c4943tlr_closed : every (GhostNGram.checkLocal c4943M c4943S 1) c4943tlr.values = true := by
  decide +kernel
theorem c4943tl_closed : every (GhostNGram.checkLocal c4943M c4943S 1) c4943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4943tll c4943tlr (by decide +kernel) c4943tll_closed c4943tlr_closed
theorem c4943trl_closed : every (GhostNGram.checkLocal c4943M c4943S 1) c4943trl.values = true := by
  decide +kernel
theorem c4943trr_closed : every (GhostNGram.checkLocal c4943M c4943S 1) c4943trr.values = true := by
  decide +kernel
theorem c4943tr_closed : every (GhostNGram.checkLocal c4943M c4943S 1) c4943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c4943trl c4943trr (by decide +kernel) c4943trl_closed c4943trr_closed
theorem c4943t_closed : every (GhostNGram.checkLocal c4943M c4943S 1) c4943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c4943tl c4943tr (by decide +kernel) c4943tl_closed c4943tr_closed
noncomputable def c4943 : VerifiedNonhalting4 := ⟨c4943M,
  GhostNGram.check_neverHalts c4943M c4943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4943t_closed)⟩
noncomputable def c4944M : Machine 4 := unpackMachine4 6155843497
noncomputable def c4944t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c30cf03c3b00330c3cc33c100cc803fc000c0c0f00030403f2
noncomputable def c4944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4944t⟩
theorem c4944t_closed : every (GhostNGram.checkLocal c4944M c4944S 2) c4944t.values = true := by
  decide +kernel
noncomputable def c4944 : VerifiedNonhalting4 := ⟨c4944M,
  GhostNGram.check_neverHalts c4944M c4944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4944t_closed)⟩
noncomputable def c4945M : Machine 4 := unpackMachine4 6159043497
noncomputable def c4945tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8c68a00009bd0a2a8a00009bd00468a00009bd05468a00009bd00023400009ba80000000000180000000006f89c00000bbe6f89c00000026ef9b0
noncomputable def c4945tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x54631026ef8eca2a31026ef8ec04631026ef8ec8d151026ef8ec5468a026ef8ec8c68a026ef8ec00011026ef8ec00231026ef8ec
noncomputable def c4945tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77558560258284) c4945tlll c4945tllr
noncomputable def c4945tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8c63400137c290463400137c295463400137c290023400137c290000000003201000004ddf32018d15400137c29a2a3400137c29
noncomputable def c4945tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8d151026f8dd28c68a026f8dd200011026f8dd20468a026f8dd2000000006438200000bbe6438200000026f86465468a026f8dd2
noncomputable def c4945tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 73015721041) c4945tlrl c4945tlrr
noncomputable def c4945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2469713610209516) c4945tll c4945tlr
noncomputable def c4945trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2340000050f55154000004838d154000004838c631026f8dd2a2a31026f8dd204631026f8dd254631026f8dd20468a00000483
noncomputable def c4945trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8d15100137a3f000114ddf3a3f0468a00137a3f8c68a00000a27000074ddf3793a2a8a00000a275468a00000a270001100003a3f
noncomputable def c4945trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30064785299) c4945trll c4945trlr
noncomputable def c4945trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x46340000955f8d1540000955fa2a340000955f8c63100137a3fa2a3100137a3f0463100137a3f5463100137a3f00234026ef54f
noncomputable def c4945trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8c63b001377e30463b001377e35463b001377e30023b001377e38c6340000955f0000c001377e38d15b001377e3a2a3b001377e3
noncomputable def c4945trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1484564035835231) c4945trrl c4945trrr
noncomputable def c4945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2409477929535) c4945trl c4945trr
noncomputable def c4945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2409517518290) c4945tl c4945tr
noncomputable def c4945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x1374ddf3026ef000090000300000), (unpackWindows 18 4 5 0x8c6345463404634a2a34002348d1548c6315463104631a2a31002318d151000118c68a5468a0468aa2a8a00000), c4945t⟩
theorem c4945tlll_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945tlll.values = true := by
  decide +kernel
theorem c4945tllr_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945tllr.values = true := by
  decide +kernel
theorem c4945tll_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77558560258284) c4945tlll c4945tllr (by decide +kernel) c4945tlll_closed c4945tllr_closed
theorem c4945tlrl_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945tlrl.values = true := by
  decide +kernel
theorem c4945tlrr_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945tlrr.values = true := by
  decide +kernel
theorem c4945tlr_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 73015721041) c4945tlrl c4945tlrr (by decide +kernel) c4945tlrl_closed c4945tlrr_closed
theorem c4945tl_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2469713610209516) c4945tll c4945tlr (by decide +kernel) c4945tll_closed c4945tlr_closed
theorem c4945trll_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945trll.values = true := by
  decide +kernel
theorem c4945trlr_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945trlr.values = true := by
  decide +kernel
theorem c4945trl_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30064785299) c4945trll c4945trlr (by decide +kernel) c4945trll_closed c4945trlr_closed
theorem c4945trrl_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945trrl.values = true := by
  decide +kernel
theorem c4945trrr_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945trrr.values = true := by
  decide +kernel
theorem c4945trr_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1484564035835231) c4945trrl c4945trrr (by decide +kernel) c4945trrl_closed c4945trrr_closed
theorem c4945tr_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2409477929535) c4945trl c4945trr (by decide +kernel) c4945trl_closed c4945trr_closed
theorem c4945t_closed : every (GhostNGram.checkLocal c4945M c4945S 3) c4945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2409517518290) c4945tl c4945tr (by decide +kernel) c4945tl_closed c4945tr_closed
noncomputable def c4945 : VerifiedNonhalting4 := ⟨c4945M,
  GhostNGram.check_neverHalts c4945M c4945S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4945t_closed)⟩
noncomputable def c4946M : Machine 4 := unpackMachine4 6165443497
noncomputable def c4946tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203c3800c10cf043fc1333c0cff0000c00c30303c003fc
noncomputable def c4946tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f3303ccf0f0f3cf03f3c30cf0f330c3cf0ff3
noncomputable def c4946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c4946tl c4946tr
noncomputable def c4946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c4946t⟩
theorem c4946tl_closed : every (GhostNGram.checkLocal c4946M c4946S 2) c4946tl.values = true := by
  decide +kernel
theorem c4946tr_closed : every (GhostNGram.checkLocal c4946M c4946S 2) c4946tr.values = true := by
  decide +kernel
theorem c4946t_closed : every (GhostNGram.checkLocal c4946M c4946S 2) c4946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c4946tl c4946tr (by decide +kernel) c4946tl_closed c4946tr_closed
noncomputable def c4946 : VerifiedNonhalting4 := ⟨c4946M,
  GhostNGram.check_neverHalts c4946M c4946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4946t_closed)⟩
noncomputable def c4947M : Machine 4 := unpackMachine4 6175043497
noncomputable def c4947tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8c68a00009bd0a2a8a00009bd00468a00009bd05468a00009bd0000006246f89c000000000018000000be189180000000006f89c0023400009ba8
noncomputable def c4947tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8c68a026ef8ec0468a026ef8ec5468a026ef8ec5468a4df13bd05468a026efbd08c68a026efbd00468a4df13bd08c68a4df13bd0
noncomputable def c4947tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77558560259024) c4947tllll c4947tlllr
noncomputable def c4947tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8d151bbeef8ec8c631026ef8ec00011bbeef8ec04631026ef8ec8d151026ef8ec00231026ef8eca2a31026ef8ec54631026ef8ec
noncomputable def c4947tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xa2a31c4eef8ec8d151c4eef8ec00231c4eef8ec8c631bbeef8eca2a31bbeef8ec04631bbeef8ec54631bbeef8ec00011c4eef8ec
noncomputable def c4947tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2412629653740) c4947tllrl c4947tllrr
noncomputable def c4947tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 73055271148) c4947tlll c4947tllr
noncomputable def c4947tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x5463400137c290023400137c29a2a3400137c290463400137c2900000c312320154631c4eef8ec8c631c4eef8ec00000000032018d15400137c29
noncomputable def c4947tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4634be277c2900234be277c29a2a34be277c29546344ddf7c29002344ddf7c29a2a344ddf7c29046344ddf7c298c6344ddf7c29
noncomputable def c4947tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2469726455561257) c4947tlrll c4947tlrlr
noncomputable def c4947tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8c68a026f8dd20468a026f8dd25468a026f8dd200000624643828c634be277c290001100137c51000000006438200000026f8646
noncomputable def c4947tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8d151bbef8dd28c631026f8dd200011bbef8dd204631026f8dd28d151026f8dd200231026f8dd2a2a31026f8dd254631026f8dd2
noncomputable def c4947tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 73055309266) c4947tlrrl c4947tlrrr
noncomputable def c4947tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1484567226055721) c4947tlrl c4947tlrr
noncomputable def c4947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77179571337452) c4947tll c4947tlr
noncomputable def c4947trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x4631c4ef8dd28d151c4ef8dd200231c4ef8dd2a2a31c4ef8dd28c631bbef8dd2a2a31bbef8dd204631bbef8dd254631bbef8dd200011c4ef8dd2
noncomputable def c4947trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x700003793002340000050f00234be18950f8d154000004838c631c4ef8dd20468a000004835515400000483000004df0c483
noncomputable def c4947trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1484554454928850) c4947trlll c4947trllr
noncomputable def c4947trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8c68a00137a3f0001100003a3f00011c3123a3f0468a4df0ca27a2a8a00000a275468a00000a278c68a00000a278d154026f89b3
noncomputable def c4947trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x46314ddf7a3f002314ddf7a3fa2a314ddf7a3f5463100137a3f0023100137a3fa2a3100137a3f0463100137a3f8c63100137a3f
noncomputable def c4947trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2481945637517887) c4947trlrl c4947trlrr
noncomputable def c4947trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33337522067) c4947trll c4947trlr
noncomputable def c4947trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8d1540000955f8c631be277a3f8c68a026f8a4f04631be277a3f8c6314ddf7a3f00231be277a3fa2a31be277a3f54631be277a3f
noncomputable def c4947trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x546344df1355f8c634026ef55f046344df1355f04634026ef55f046340000955f546340000955f8c6340000955f54634026ef55f
noncomputable def c4947trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2861152593810783) c4947trrll c4947trrlr
noncomputable def c4947trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x23b4ddf77e35463b001377e38c63b001377e3a2a3b001377e38d154001377e38d15b001377e30023b001377e30463b001377e3
noncomputable def c4947trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8c63bbe2777e30463bbe2777e35463bbe2777e30023bbe2777e30463b4ddf77e35463b4ddf77e38c63b4ddf77e3a2a3bbe2777e3
noncomputable def c4947trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2861183965034467) c4947trrrl c4947trrrr
noncomputable def c4947trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2469727761937759) c4947trrl c4947trrr
noncomputable def c4947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1484552457386559) c4947trl c4947trr
noncomputable def c4947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2412629691858) c4947tl c4947tr
noncomputable def c4947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x26f8be2774ddf7001374df13026ef4df0cbe18900009c31230000300000), (unpackWindows 18 4 5 0x8c6345463404634a2a34002348d1548c6315463104631a2a31002318d151000118c68a5468a0468aa2a8a00000), c4947t⟩
theorem c4947tllll_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tllll.values = true := by
  decide +kernel
theorem c4947tlllr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tlllr.values = true := by
  decide +kernel
theorem c4947tlll_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77558560259024) c4947tllll c4947tlllr (by decide +kernel) c4947tllll_closed c4947tlllr_closed
theorem c4947tllrl_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tllrl.values = true := by
  decide +kernel
theorem c4947tllrr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tllrr.values = true := by
  decide +kernel
theorem c4947tllr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2412629653740) c4947tllrl c4947tllrr (by decide +kernel) c4947tllrl_closed c4947tllrr_closed
theorem c4947tll_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 73055271148) c4947tlll c4947tllr (by decide +kernel) c4947tlll_closed c4947tllr_closed
theorem c4947tlrll_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tlrll.values = true := by
  decide +kernel
theorem c4947tlrlr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tlrlr.values = true := by
  decide +kernel
theorem c4947tlrl_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2469726455561257) c4947tlrll c4947tlrlr (by decide +kernel) c4947tlrll_closed c4947tlrlr_closed
theorem c4947tlrrl_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tlrrl.values = true := by
  decide +kernel
theorem c4947tlrrr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tlrrr.values = true := by
  decide +kernel
theorem c4947tlrr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 73055309266) c4947tlrrl c4947tlrrr (by decide +kernel) c4947tlrrl_closed c4947tlrrr_closed
theorem c4947tlr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1484567226055721) c4947tlrl c4947tlrr (by decide +kernel) c4947tlrl_closed c4947tlrr_closed
theorem c4947tl_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77179571337452) c4947tll c4947tlr (by decide +kernel) c4947tll_closed c4947tlr_closed
theorem c4947trlll_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trlll.values = true := by
  decide +kernel
theorem c4947trllr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trllr.values = true := by
  decide +kernel
theorem c4947trll_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1484554454928850) c4947trlll c4947trllr (by decide +kernel) c4947trlll_closed c4947trllr_closed
theorem c4947trlrl_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trlrl.values = true := by
  decide +kernel
theorem c4947trlrr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trlrr.values = true := by
  decide +kernel
theorem c4947trlr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2481945637517887) c4947trlrl c4947trlrr (by decide +kernel) c4947trlrl_closed c4947trlrr_closed
theorem c4947trl_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33337522067) c4947trll c4947trlr (by decide +kernel) c4947trll_closed c4947trlr_closed
theorem c4947trrll_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trrll.values = true := by
  decide +kernel
theorem c4947trrlr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trrlr.values = true := by
  decide +kernel
theorem c4947trrl_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2861152593810783) c4947trrll c4947trrlr (by decide +kernel) c4947trrll_closed c4947trrlr_closed
theorem c4947trrrl_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trrrl.values = true := by
  decide +kernel
theorem c4947trrrr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trrrr.values = true := by
  decide +kernel
theorem c4947trrr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2861183965034467) c4947trrrl c4947trrrr (by decide +kernel) c4947trrrl_closed c4947trrrr_closed
theorem c4947trr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2469727761937759) c4947trrl c4947trrr (by decide +kernel) c4947trrl_closed c4947trrr_closed
theorem c4947tr_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1484552457386559) c4947trl c4947trr (by decide +kernel) c4947trl_closed c4947trr_closed
theorem c4947t_closed : every (GhostNGram.checkLocal c4947M c4947S 3) c4947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2412629691858) c4947tl c4947tr (by decide +kernel) c4947tl_closed c4947tr_closed
noncomputable def c4947 : VerifiedNonhalting4 := ⟨c4947M,
  GhostNGram.check_neverHalts c4947M c4947S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4947t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
