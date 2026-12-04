import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def c194M : Machine 4 := unpackMachine4 21764773207
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd3008f3130c433103c43c0cf033000003000c300031
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3c3803f30fcfc2ff08cc23c0bf02f308c0e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 21764781367
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f3038c02f008cce0fc4c3103c700c000300000c40fd
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 21764781567
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd30c4f3103c703cccf33000003000c300031
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f333803f30ffcc2303bf02f008f023308f0e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 21828789207
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4c023cc4c310cc40f1cf030c00f0330000030000300031
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00fcf0e0c0cc3fff083c23f08cc23c0bf02f308c0e
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 21956789207
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f30380c20f0830330080f103f4031000300030c7c02
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 22148789207
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd3008c313cc40f1c3033c00003000cc00031
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e0c0c03f0f0bfc23c0bf02f308c0e
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 22212789207
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd3008c313cc40f1c3033c00003000cc00031
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e0c0c03f0f0bfc23c0bf02f308c0e
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 22276789207
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c023cc40f103f73c000c73000003000c300c31
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f000c30300fffc2303bcc23c0bf020f08f0e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 22340789207
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103f73c000c73000003000c300c31
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0030c0c03fff08c0efc0bcc20f08f0e
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 22468789207
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d03f4f3100c4c3103c4cc0cf033000003000c300fc0
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3333038f0e00ffcc20f0bf02f008f02030bfc2
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 22596789207
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c023c080fd3cc40f1300b3c000c73000003000c300c31
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0ccc03f30fffc230383c2330bcc23f08f0e
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 22788789207
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc0203c43313cc40fd00c70c0cf0330000030000300c31
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f3c3833330fcfc2ff0bcc2fc08cc20f08c0e
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 22852789207
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd3008c313cc40f1c3033c00003000cc00031
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e0ccc03f0f0bfc23c0bf02f308c0e
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 22916789207
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103f73c000c73000003000c300c31
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e0ccc03f0f0bfc2fc080c2f308c0e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 22980789207
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103f73c000c73000003000c300c31
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03cc3f300fcc0e3c383c2fc0bcc2ff08333
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 21892797207
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff008c0e0f0c0f103f4031000300030c4c02
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 22148797207
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f403130c4f31cc030c000030000c033c0
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e0f0c03ff30bfc2f008f02fc08c0e
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 22212797207
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f0080f10cc4f3103f73c000c73000003000c300c31
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0f0c03f30fffc2303bcc2fc08cc23f08f0e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 22276797207
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c023cc40f103f73c000c73000003000c300c31
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f000c3c300fffc2303bf020c08f02f308f0e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 22340797207
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103f73c000c73000003000c300c31
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc3030f0c03f3038f0efc0bcc2ff08003
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 22660797207
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0fcfc02303803f0ff40f103f4031000300030c4c02
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 22788797207
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd3008f3130c433103c43c0cf033000003000c300031
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f3c383f330fcfc2ff08cc23c0bf02f308c0e
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 22916797207
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103f73c000c73000003000c300c31
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0ccc3f300fffc2303bcc2fc080c20f08f0e
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 22980797207
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff008c0e0fcc0f103f4031000300030c4c02
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 21767845207
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f3008c0ef03b0f133c7031000003103c7cf1
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 21835093207
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c023cc40f103370c000c43000003000cc00c31
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f300cf0300ffcc2303bf02cc08f02c308f0e
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 21835173207
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc08c02f0080fd3cc40f1c008c31cf00031c300000c0033000f00331
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33f3c0cf0e300c03fff0b3c23f08cc2fc0b0c2f308c0e
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 21899045207
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff00c03ff038c023038c03f3c70f133c7031000003103c7002
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 22155045227
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000000c00c7002
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 22155045247
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000000c00c7002
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 22155045267
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02303800303c4002000000c00c7002
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 22155045287
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e000cc0303c7002000000c00c4c02
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 22155045327
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000000c00c7002
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 22155045347
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000000c00c7002
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 22155045367
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02303800303c4002000000c00c7002
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 22155045387
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e000cc0303c7002000000c00c4c02
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 22155045467
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000003c00c7002
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 22155045487
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000003c00c7002
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 22155045527
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203c7002300803100000c000f0331
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0300fcf0ec308cc23038c03
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 22155045547
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000003c00c7002
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 22155045567
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3033c0cf0ec308c0e300cf02300b30203c400000f0031c0080c2
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 22155045587
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf03030cf0ec308c0e300f302c008c0200c40000c0003c03c4f02
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 22219053207
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c00d000003103c7002
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 22219093207
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c00d000003103c7002
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 22219133207
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc023038c0303c403d0000c0000c7002
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 22219173207
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330200f7002300833100000c000c40f1
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0300fcf0ec308cc23038c03
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 22283045207
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc00e3038003000b002000003103c4c02
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 22347045207
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e300f002000003103c4c02
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 22603093207
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c02f00b30203c40cd000030000c7002
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3ccc03f30fcf0ec30bcc23038c33
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 22603173207
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02c30b302300bc023c080f103f403100003c00cc7002
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3ccc03f30fcc0e3c38fc2f30b3c2ff08c33
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 22795045227
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc023038c3300c40f1000000c0333002
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 22795045267
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f02c008c020c0833103c40cc00000c000c4002
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f30cc3333ccc30e3c3800ec308cc23038033
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 22795045287
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e30cc0f100000cc00c7002
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 22795045327
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccf333038f02c308f0e30080f1c0080cc000030000c7302
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 22795045347
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b002300833100000cc00c40f1
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3300fcf0ec308cc23038c33
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 22795045367
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b002300830200c433100000c003300f1
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30ccf3300fcf0ec308cc23038033
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 22795045387
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203c7002300803100000c00330331
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cccf3300fcf0ec308cc23038c33
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 22795045467
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e30cc0f100000fc00c7002
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 22795045527
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b002300b30200c433100003c003f00f1
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30ccf3300fcc0e330b3c23f08f0e
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 22795045567
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02c30b002300b30200c433100000c003f00f1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3333ccc03f3038f0e0f0b3c23f08c33
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 22795045587
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b002300b30200c433100003c003f00f1
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf330fcc03f3038f0e330b3c23f08c33
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 22859093207
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccf333038f02c308f0e30080cdc008031000030003c7302
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 22859173207
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b002300b3020cc40f100003c000c40fd
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30ccf3300fcc0e330b3c23f08f0e
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 22923045207
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308302cc08f02000b002000003103c4c02
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc330cccf333c380ce0038c0e0c38033
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 22987045207
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ce7000052a839c00014a8002a9ad826000a001a098002814d826000ad6b609800035a9281000a0000c2800000c92810000000040000000022810000a6a4a04058000051a
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5829ad736739cd6b5cda0e729ad73601600535cd9ce729ad7362c1ca6b5cd9ce7014d736839c0535cd8b07000a736739c0029cda0e7000a73601600029cd8b07014d736
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757793293610) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20e7014d6bb2c1c0535aec058000a6bb839c0029aecb07000a6bb739c0535aec00029ad4970000d6b525c00000064972c1cd6b5cd805835ad7360000053525dce7000a6bb
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa6b5b0c002b5ad6c30160d6b5aec002800a6c3000a0535b0dce735ad6bb839cd6b5aecb0729ad6bb739ca6b5aee0e729ad6bb0160a6b5aecb0735ad6bb
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23623685819) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261088130870) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ad6a9ad029a00280030000), (unpackWindows 6 3 5 0x58160e839ce7380028000), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757793293610) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23623685819) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261088130870) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 21838245207
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffc0e3008c0ec00f0f133c7031000003103c7cf1
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 21902245207
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffc0e3008c0ec00f0f133c7031000003103c7cf1
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 22158253207
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0ec00c0f10000c0000c400d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 22158269207
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300300fcc02303800303c400d0000c0000c4002
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 22158293207
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0ec00c0f10000c0000c400d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 22158309207
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300300fcc02303800303c400d0000c0000c4002
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 22158317207
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e000f00303c400d0000c0000c4c02
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 22158333207
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0ec00c0f10000c0000c403d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 22158373207
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cc40f100f40c00000c003c00031
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c300ff0033308c0e3c3b303
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 22158389207
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff303c30f0033038f0e0c0cf0200f4c0200c40003000f0003c40c2
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 22158397207
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30f0033038f0ecc0cc0203c403d3c00000300030000c4f02
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 22222293207
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080cd300bc0230c4f31000030000c40f1
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fc30c03f30ff003f308c0e3c3b303
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 22222373207
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02330bc0203f4c023c083313cc403100003c030c40f1
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3fcf0c03f30ff003cc0cc0e3f0bfc23c3b0c3
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 22286245207
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303b00303c400000c4c02
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 22350245207
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc02000003103c4c0e
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 22478253207
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fcc0ec034c02f03bcf1c3c4cf1c0c4000300003103c400d
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 22478293207
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033000fcc00d0c008300e000c400f1000003000cc000000d
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 22478309207
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c008300e300cc00f1000033000000c4c00d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 22478317207
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0c008300e300cc00f130034f000000033000000c4300d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 22478381207
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fcc0ec0f4c02f03bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 22542293207
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5b00cda45016d4436914000369251500000434a04000290d2812da2da49ea4b68800028100000008a0400299b495800000000400000524a100000a86d25600004942281
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16d492a28cb68b6886bf00000021a5c0004948697016c000228ed1799b444ab45e86d11280028008b36000a0001028002d24a40a000b2522cd8b688006697
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3097342509826) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x86d0cda3692a21a03369253688929000200030000), (unpackWindows 4 3 5 0x16c5b440028000), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3097342509826) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 22606245207
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffc0e3008c0ec0cf0f133c7031000003103c7cf1
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 22798253207
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300833103c430d0f00fc000000c03300031
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f3c3b0333308fc2303b333
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 22798269207
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0203080f10c34c023f0003100000c03300331
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cff333c3cf3f33c3b0330f08fc23038333
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 22798293207
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3cf3f3c0ccc0e3c3b33330080f10c34fc00000cc000c4f02
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 22798309207
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c080f10c340023f0003100000c03300331
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f00cf0333f08c0e3c3b333
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 22798317207
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f10c34c023f0003100000c03300331
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f00cf0333f08c0e3c3b333
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 22798333207
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0ec0cc0f10000cc000c433d
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 22798373207
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f10cf4c023f0003100000c03300331
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc3cf3f300ff0333f08c0e3c3b333
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 22798389207
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0203080f10cf4c023f0003100000c03300331
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03fc0cc3333f08c0e3c3b333
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 22798397207
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f10cf4c023f000310000cc00f00331
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03fc0cf3333f08c0e3c380f3
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 22926245207
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fcfcc03fccccf0ec0cf0f33f08f0233080f100000313008c0e
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 21780669447
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff00800e30380f10334031000003c30c4c02
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 21908645487
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4c3c000003cc0f3c3c
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc0300ffc0ef3c4c023038c03
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 22548645567
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080f133c4c3c000030000f0031
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0cccf0e0308c0ef03bf0e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 22555093207
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080cd0008c0230c4f31000030000c40f1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00cc03f30fcc0efc0bcc20038f0e
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 22555173207
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008f0203f400230083313cc403100003c030c40f1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f00cc03f30fc00e3038fc2330bcc2ff08f0e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 22820677207
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc34f0d03c40310cc4c0d3f03cc00f03f000003c003303fc0
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3f303cf0f3cfccf3ec0ccfc23c08cc230fb333
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 22948677207
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f13034f0df303fc00003c00fc00031
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f3cfb0333308fc230fb333
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 21796701207
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c0230f80f10003c0000c400d
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 21860709207
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 21924709207
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 21988709207
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 22052709207
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 22180709207
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 22244709207
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 22308709207
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 22372709207
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 22500709207
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 22564709207
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c340cd0034f3103c4c0d00c7f00f303c000000c003c00c31
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc03330f8f3e00fff02f308302300bc023c0803e
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 22628709207
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 22692709207
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d30340310000c00f0000f1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33f0cfc3e300803e30f8033
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 22820709207
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10037cc000c43313c03f000000c00f0000c0
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3e3cf80333c08cc23c34002300803e
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 22884709207
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 22948709207
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303403103c400d3c03f000000c00f003cc0
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3e00cc333030803e0008c023c08c3e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 23012709207
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cc3f330f8c0200f803330340f10037c000000c0000c4002
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 21796717207
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0230f80f10003c0000c4c0d
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 23012757207
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc0230fbc3303c4c3d0003c0000c43fd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 21796773267
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f1f3000cc00c7f000303c000000c003c00cc0
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f30f833e3cf8f023308f3d30f433d300803e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 21796773287
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f4c0230f80310003c0003300f1
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 21796773487
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f40fc00c4331f3003c00003c00fc03fc0
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcf3e00fcc3f3308fc203f4c023c08c3e
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 21796789247
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0300310003c003033031
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccfef3f803ff0f80fef0f4c0230fb0fe
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 21796789327
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe00fcc3d3008c3e30300310003c0000300f1
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 21796789387
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0230f80fe00c40f10003c003030c3d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 21796789427
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0230f80fe00c40f10003c0030f0c3d
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 21796789447
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f4f03dfc0f400f13c0c7f0310c0f7f0fc0c3f0f0fc3c0f000003c000303cfc0f00031
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f000fcf03f3cff803fe0cffbf3fe3c3f800fe0c3fbf002fc3f430020c0fbf0fe
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 21796789527
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3e3cf80fe3c08cc230f4f3d3008fc2
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 21796789567
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0230f80fe00c40f10003c0030f0c3d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 21796797227
noncomputable def c327tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17770008a34751c86ce8d2ebb8000820751c00228d0b770008a34016e0002081cbb8000820000000004028ea0000820bba800020828bb8000820
noncomputable def c327tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5ddc0000d017770213a34751c0000d00b7700003405ddd36ce8d1d470213a345ddc86ce8d1d474db3a342ddd36ce8d0b770213a34
noncomputable def c327tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787893402164) c327tllll c327tlllr
noncomputable def c327tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28bbb66d74cbaeed9b5d32eea366d74c016ed9b5d31cbbb66d74ca2ee0435d32ebb810d74cbba80435d3005b810d74c72ee0435d328ea366d74c
noncomputable def c327tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa2ee0041d32eea001074c016e0041d31cbb801074ca2ef09b5d32ebbc26d74cbba909b5d3005bc26d74c72ef09b5d328ea001074c
noncomputable def c327tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811662620492) c327tllrl c327tllrr
noncomputable def c327tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811594069836) c327tlll c327tllr
noncomputable def c327tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ebb80065b9a3a804356e405b80065b972ee00196e68bb80065b9000109b4a068ea00065b900000008a04000010d2810000d9b4a06eea00065b9
noncomputable def c327tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaeed9b56e405bb66d5b972eed9b56e68bbb66d5b9baee04356e68ea366d5b9016e04356e5cbb810d5b9a2ee04356e6eea366d5b9
noncomputable def c327tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3223910929849) c327tlrll c327tlrlr
noncomputable def c327tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ddcd9b5744b77010d5d15ddc0435745d47366d5d1a2ef09b56e6ebbc26d5b9bba909b56e405bc26d5b972ef09b56e5d47010d5d1
noncomputable def c327tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x75160436774002810d9dda3960436776ee5810d9dd751c0041744b7700105d1751d09b5744b77426d5d15ddd09b574577700105d1
noncomputable def c327tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612548855249) c327tlrrl c327tlrrr
noncomputable def c327tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811662620089) c327tlrl c327tlrr
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211427645260) c327tll c327tlr
noncomputable def c327trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ee5c26d9dd751709b6775775b66d9dd000b09b67768e5c26d9ddbb96d9b6775d45b66d9dd5dd60436774002b66d9dda396d9b6774b75b66d9dd
noncomputable def c327trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2dd6000106977580109dd000a0001029d45800041abb960042775d4580109dd5dd709b677400280109dda3960042774b7580109dd
noncomputable def c327trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787525065181) c327trlll c327trllr
noncomputable def c327trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x751686ceed8002a1b3bb6a39686ceedaee5a1b3bb675160022ed8b758008bb6000a0022eda8e58008bb6bb960022ed97758008bb6
noncomputable def c327trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb96084eed9775cdb3bb6000a084eeda8e58213bb6bb9736ceed9d45cdb3bb65dd686ceed8002cdb3bb6a39736ceed8b75cdb3bb6
noncomputable def c327trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787490749366) c327trlrl c327trlrr
noncomputable def c327trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612089132058) c327trll c327trlr
noncomputable def c327trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7700086af5ddc0021abc0004db36970000084da5dd4700086afbb96000110800000086972dd6084eed97758213bb6a396000110800021b3697
noncomputable def c327trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbba886cdabcb7721b36af5ddc86cdabe8ea21b36afa2ee0021abeebb80086afbba80021abc05b80086af72ee0021abdd4721b36af
noncomputable def c327trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811593000623) c327trrll c327trrlr
noncomputable def c327trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72ef36cdabe8ea4db36afbba936cdabc05bcdb36af751d36cdabcb774db36af72ee86cdabe8bba1b36afbaee86cdabd7774db36af
noncomputable def c327trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaee084dabc05b82136af72ee084dabe8bb82136af5ddc084dabe8ea02136afbaef36cdabdd4702136af2ddc084dabeeea02136af
noncomputable def c327trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2799192192687) c327trrrl c327trrrr
noncomputable def c327trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24597182127) c327trrl c327trrr
noncomputable def c327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011523267510) c327trl c327trr
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787456514525) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2139b6686cc008426d6cda04340040000), (unpackWindows 16 3 5 0xbaef45ddcbb80b7bba9475177716ee751cbbacb75ba8bbb97472c0028000), c327t⟩
theorem c327tllll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tllll.values = true := by
  decide +kernel
theorem c327tlllr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlllr.values = true := by
  decide +kernel
theorem c327tlll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787893402164) c327tllll c327tlllr (by decide +kernel) c327tllll_closed c327tlllr_closed
theorem c327tllrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tllrl.values = true := by
  decide +kernel
theorem c327tllrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tllrr.values = true := by
  decide +kernel
theorem c327tllr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811662620492) c327tllrl c327tllrr (by decide +kernel) c327tllrl_closed c327tllrr_closed
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811594069836) c327tlll c327tllr (by decide +kernel) c327tlll_closed c327tllr_closed
theorem c327tlrll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrll.values = true := by
  decide +kernel
theorem c327tlrlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrlr.values = true := by
  decide +kernel
theorem c327tlrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3223910929849) c327tlrll c327tlrlr (by decide +kernel) c327tlrll_closed c327tlrlr_closed
theorem c327tlrrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrrl.values = true := by
  decide +kernel
theorem c327tlrrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrrr.values = true := by
  decide +kernel
theorem c327tlrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612548855249) c327tlrrl c327tlrrr (by decide +kernel) c327tlrrl_closed c327tlrrr_closed
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811662620089) c327tlrl c327tlrr (by decide +kernel) c327tlrl_closed c327tlrr_closed
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211427645260) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327trlll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trlll.values = true := by
  decide +kernel
theorem c327trllr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trllr.values = true := by
  decide +kernel
theorem c327trll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787525065181) c327trlll c327trllr (by decide +kernel) c327trlll_closed c327trllr_closed
theorem c327trlrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trlrl.values = true := by
  decide +kernel
theorem c327trlrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trlrr.values = true := by
  decide +kernel
theorem c327trlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787490749366) c327trlrl c327trlrr (by decide +kernel) c327trlrl_closed c327trlrr_closed
theorem c327trl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612089132058) c327trll c327trlr (by decide +kernel) c327trll_closed c327trlr_closed
theorem c327trrll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrll.values = true := by
  decide +kernel
theorem c327trrlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrlr.values = true := by
  decide +kernel
theorem c327trrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811593000623) c327trrll c327trrlr (by decide +kernel) c327trrll_closed c327trrlr_closed
theorem c327trrrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrrl.values = true := by
  decide +kernel
theorem c327trrrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrrr.values = true := by
  decide +kernel
theorem c327trrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2799192192687) c327trrrl c327trrrr (by decide +kernel) c327trrrl_closed c327trrrr_closed
theorem c327trr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24597182127) c327trrl c327trrr (by decide +kernel) c327trrl_closed c327trrr_closed
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011523267510) c327trl c327trr (by decide +kernel) c327trl_closed c327trr_closed
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787456514525) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 21796797327
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff30f8c3d3008cfe03c7c0c00c400c0003c0030303f1
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 21796797347
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff3008c3e33f80f10fc7c0c0003c0000c4c3d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 21796797367
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff3008c3e33f80f10fc7c0c0003c0000c4c3d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 21796797467
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22810000032ca04059800e6c40166e8a5b126d9ba296c49b660039b126d980c96c4016698a5b126d9800071800000000400059800071801660325b126d9a6296c4
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb36800e8cd6cda003a335b36ba298cd000ae8a6334b36ba298cd000a003a334002a6298cd2cda98a6334b3680c98cd0000e8aca0400280c98cd6cda0326335b36a6298cd
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40022657) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x281d19ae2cda0000ce800299319ae6cda074669800280069ae000b14c66b8b36c5319a66cdb14c6698b3699319a62cda001a699b3680069a66cda64c6698b3681d19a6
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16607452de6d981d14b79b6664c52dc059c5314b79b6714c52dc05980064b79b6600192dc00045315970000001965c00019315970000074565c05999314b7
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870055605050) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089418) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1d18a6264c40073a294c5203240030000), (unpackWindows 6 3 5 0x26d980b36cda59b40028000), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40022657) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870055605050) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089418) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 21796797527
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x331fff00310ff0cfcf3f0ffcf0f03c0ff03f000003c00f303f3c
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc0ff3ff8f3e33f803f3f08f023308f3d0fc4c3d3008c3e
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 21796797547
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c40f10fc7cfc0003c00f0f3ffc
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fccfe3ff4c0230f8ffe
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 21796797567
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff3008c3e33f80f10fc7c3c0003c0000c4c3d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 21799853367
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c0fc3002fc008303e3c0c400f100000c00c000c430cd
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 21799853567
noncomputable def c336tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15734a05715800089900000008a057193aaeab4bc64eabaad0000010d281bc646abaad00591aaeab45c646abaad17190006ab4000000004000590006ab4bc64001aad00593aaeab4
noncomputable def c336tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb57365762b88000302016f57562e5715d5d58b9bc5757562e400280cd95dbc5603562e4b78d5cd92d5c5603562e4b7880cd92d016e00022862b880cd92d8ae357364b405b80d58b9
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235586771097) c336tll c336tlr
noncomputable def c336trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ae26ab9758b789aae5d68ae2001975a2b8d5d574a2de35755d28b7880065d62de20355d2800280d574a8ae20355d280029aaebb6000a00010280028008bb6000aeabaed8002d5d574a
noncomputable def c336trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f15baae6c7016eeab9b1c05b9aae6c75c566ab9b1ef159aae6c75c56eab9b1d71580066c7bc560019b1c0001aae6972de2eab975800000086970000eab9a5c05b80066c7
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386050082262) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788260717314) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1575406abaae355c00200030000), (unpackWindows 7 3 5 0x2dcb78c571bc56b8ac0028000), c336t⟩
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tll.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tlr.values = true := by
  decide +kernel
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235586771097) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trl.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trr.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386050082262) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788260717314) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 21799909207
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc334f0f1fc3c430cdfc0c400f10000000313c0c430f1
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fcf33efccf8003ffc0f8033efc008303e3c0f8333e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 21799917207
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59ae0b6c101660001e8405980cb6c19b66032db040002e0b2810000000040000000022810000042ca066d98000799
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6cde0000c09b36ae0b84d2cde0000c08002ae0b84d000a032e134b3680cb84d6cda032e134b36ae0b84d
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669773108929) c338tll c338tlr
noncomputable def c338trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b36c1709ae6cda65c26b8002c1709ae2cdb05c26b800299709ae2cda001a6b9b3680069ae000a00226b8b3699709ae
noncomputable def c338trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9b6600196fe6d9c1705b7016600196fe6d999705b7000065c165c0004170597016665c16dc059c1705b7
noncomputable def c338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34199) c338trl c338trr
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089674) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x105c0cb82e0b019600200030000), (unpackWindows 6 3 5 0x26d980b36cda59b40028000), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669773108929) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338trl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trl.values = true := by
  decide +kernel
theorem c338trr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trr.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34199) c338trl c338trr (by decide +kernel) c338trl_closed c338trr_closed
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089674) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 21799989207
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c0fff0020c0f803fe003c430fd0000000313c0c43002
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 22183997207
noncomputable def c340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cf10fc7ff1f0c7f31000030000c40f1
noncomputable def c340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f020ff4ffd03f4cfdf3f7ffd
noncomputable def c340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c340tll c340tlr
noncomputable def c340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcfe3ffbffe3cfbf3eff08c3ef0f8cfe
noncomputable def c340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f30ffc3f3cfccff
noncomputable def c340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c340trl c340trr
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c340t⟩
theorem c340tll_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tll.values = true := by
  decide +kernel
theorem c340tlr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tlr.values = true := by
  decide +kernel
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c340tll c340tlr (by decide +kernel) c340tll_closed c340tlr_closed
theorem c340trl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340trl.values = true := by
  decide +kernel
theorem c340trr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340trr.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c340trl c340trr (by decide +kernel) c340trl_closed c340trr_closed
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part057
