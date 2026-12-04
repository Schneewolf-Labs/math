import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c687M : Machine 4 := unpackMachine4 3875975437
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0c3c00c0c30f0c3c3c
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0fe0ff80cff3f43c20fc40fd33f403e
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 3875975457
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c7c3c33f03f000c0c3030f3cfc
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccfef3f83fe0f0803e03f7cfdfff40fe
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 3875975537
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0c3c00c0c300fc00fc
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fe033c03e0fc40fd0f080fe
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 3875975557
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3fe033c03e0ff43c203f83f13ff00f130f003030c03f033f00fd
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 3875975577
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ff80cf00f80fd0f080fe03c4cfc3ff03f000c0c3030f03f1
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 3875975597
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ff80cf00f80fd0f080fe03c4cfc3ff03f000c0c3030f03f1
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 3875983237
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf103c70f1cf30ccc0f30fcc033300c3030c3000c303000330cc
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcff80fe0ff80cf3f083c2cf080fdcfc4ff1c3f403e
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 3875983337
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30c0c0c30f0c33c0ff000c0c303cc000c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0fe0ff80cf0f0803e0fc40fd0ff433e
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 3875983357
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0fe0ff80cf0f0803e0cf40fd0ff433e
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 3875983377
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0c3033c0c0c
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fe033c33e0ff43c200f80fe
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 3875983437
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc3ff3ffc30f3c3c00c0c30f0c0cfc
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c03e03f83fe3ff7ffd33f7cfd0ff43c2
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 3875983457
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd03c43f1f0f4cfc3ff0c3c00c0c30f0f3c31
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccfef3f83fe0f0803e0ff4ffdfff40fe
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 3875983537
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0c3c00c0c300fc00fc
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fe033c03e0fc40fd0f080fe
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 3875983557
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ff80cf00f83fd0f080fe0fc4ffc03c4c3c00c0c3033f00fd
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 3875983577
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf03f83c200f83fe0fc4ffc03c4c3c00c0c3033f00fd
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 3875983597
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf03f83c200f83fe0fc4ffc03c4c3c00c0c3033f00fd
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 3875991217
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0803e03c403030c00fd
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 4003999217
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c0fd00c0c3003c43c2
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 4131999217
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c0fd00c0c3003c43c2
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 4259999217
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0fc30033c0f3e00f08003e00f0c00fd003c40cf10cfc000300c0c00f300ffc00ffd
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 4323999217
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0033c03c2000f803c3003c400fd000c0303003cc40cc2
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 1 3 2 0x0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 4387999217
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f08003e00f0c00fd000c03030003c40f02
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 4451999217
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff400f1003f40cfd0fcc033f0000c030300f0c03ff0
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03c303f0c00cf0000c0c03000f80c3e03cf80f03
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 4771999217
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc2c3c40fd00c0c3003c70fd
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cff3c0f83f3cfcfff3
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 5091999217
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf000f803f303fcc00fd000c03030003c403c2
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 3879055237
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c4cf13034c3100c3030c0300f1
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0ffb3fe033c0fecf08fc200fb0fe
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 3879055337
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0fe0ff83c20334ccd00f8cf130c40f10030030c0c0c30c030c0d
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 3879055357
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe033c03e33343c203f80f133c700c00c303030c4c0d
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 3879055437
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d03340f1c3c4cf100f303c00c303030c0c31
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f0fe0ffb3fe3f0803e33343c2cf080fe
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 3879055457
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c4cf13034c3100c3030c0f00f1
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0ffb3fe033c0fecf08fc200fb0fe
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 3879055537
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c40f1c3f03fccff0ff0c0f0cf000c30300fc00fc
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c03e03f83fe0f34fcd0fc4c0d33343c2
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 3879055557
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe033c03e33343c203f80f133c703c00c303030c4c0d
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 3943063217
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2303400233080f100c303130c70f1
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033f0fe3f0803e03f8003
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 4583063217
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x203080cd0034c0dc334c3103c403100c0c30c0c70f1
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00cc00fc03c03e03fb3c233083c23f0b0fe
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 3943071217
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf000c0cf03f8fc200fb0fe0f08c0dc0080f100c0c31c3c73c2
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 4583071217
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300230340cdc3340f100c0c3030c70f1
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c033033c0fecf08fc200fb0fe
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 3943079217
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc3f803e03fb003cf08c0d0f080f100c0c31c3c4fc2
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 4583079217
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080cdc33400203c70f100c0c3030c4c0d
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033f0fe3f0803e03f8033
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 3879095237
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03f80f100c000c30c4c0d
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 3879095337
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03f80f100c000c30c4c0d
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 3879095437
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf13fc4f310cf0c3103c4cf03fc033000c0c303cc003c
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0cf80fe0ff8fcd0f08ccd3c340cd0f3403e
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 3879095457
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03f80f100c003c30c4c0d
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 3879095537
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f10cf0c3100c00f000f0f31
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0fe0ff80cf0f0803e3c34ccd3f3433e
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 3879095557
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03f80f100c003c30c4c0d
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 3943103217
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf03f83c200f8003000800d3034c3100c003103c40c2
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 4583103217
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd003c4000d0c0343031000c03030000c40331
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf000cc000f00c3c003e003080cc200f0800fe
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 3879111217
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e03f8c0d00c0c3103c43c2
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 3943119217
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c03e03f8003303400200c0c3103c43c2
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 4583119217
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f34c0d0334ccd3fc0c3100c0c3033c00f1
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c333003c30f03f83fe03083c200f8033
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 3879135237
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c4cf1f3c7c0c00c3030f0c0c31
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cffefff80fef3f43c200f83fe
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 3879135337
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe033c3c230f4cfd00fbc0c30c400c00c3c3030300f1
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 3879135357
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe033ccfd0f0803e30c40f100c3c30f030c3d
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 3879135377
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4c3df0f4c3100c3c30f033c31
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccfef3fbc3e0f0803e30f80fe
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 3879135437
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f80cff3f43c200f80f130f7c3c00c3c3030c4cfd
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 3879135457
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccfef3f803ef3f43c203fbc3d03c4c3d30c4030f0c3c3cf0c4cfd
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 3879135537
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0fe0ff80cf3ff43c20fc4c3d33f403e
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 3879135557
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe033ccfd0f0803e30c40f100c3c30f0f0c3d
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 3879135577
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf33fbcfe00fbcfd0f080fef0f40f130f7c3c00c3c3030c4cfd
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 3879135597
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c4c3d33f4c3100c3c30f0f00f1
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0cfc33c0fe3f0803ec0fb0fe
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 3879143217
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f80cf00f80fe33f8c3df0f7c3100c0c3103c43c2
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 3943151217
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f003033c0feff0803ec3fb3c2f0083c2c3c403030c40f130f4fc2
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 4583151217
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0083c2f0f40fdc3f40f1c3c4c3100c0c30f0c4c3d
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ccfef3fb03330f80fe3f0bfc200fb0fe
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 3943159217
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0bcfd30f4cfdc00b0f133c4c3100c303003c7cf1
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fc03fff8003f03c3fecff80feff0803ec3f8ffe
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 4583159217
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f700203f70fd33f40f1c3c7c3000c0c3030c4c3d
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cff0ccc0ff03c0fec3fbfc2cf08fc200f8033
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 3879175237
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200f80fe30c40f100c000c0330c3d
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 3879175257
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f10fc403d03303cc00c00f00fc0c31
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f83fe033c3c233f43fd3ff403e
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 3879175277
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03f80f100c00cc30c4c3d
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 3879175337
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f133c4ff10f30c3100c03300330f31
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f83fe033c03e33f4ffd0f0833e
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 3879175437
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03f8cfd30c40f130f7cfd
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 3879175457
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03f80f100c00fc30c4c3d
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 3879175477
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7c3103c7cfc00c00fc33f0c31
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccfef3fbc3e0f0803e30f80fe
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 3879175537
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3fe033c03e3ff43c203f8c3d03c43f10ff00300fc00fc30c4cfd
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 3879175557
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ff80cf00f8ffd0f080fe30f40f10fc43fc00c00fc30c4cfd
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 3879175577
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03f80f100c00fc30c4c3d
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 3879183217
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ff80cf00f8ffd0f080fe33f4c3d03f40f100c0c310fc43fd
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 3879191217
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e03f8c3d00c0c3103c43c2
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 3879199217
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e03f8c3d00c0c3103c43c2
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 3946247217
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cfc200fb00330083c200c00f1c3c73c2
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 4010247217
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc308c02030b0f100c003103c4002
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c003cf08fc200fb003
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 4266295217
noncomputable def c766tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x156a15c64019000855a2d6102c000855e0b48c000215780000000031404f2d82156a14040b60855a8501840b000215180000000000c00640b0002151800018855a8500640b00021578
noncomputable def c766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1840b00001e222d2300000788800000031460200001a8571808019000000b0e1902d56a15d85840b55a857613cb4802158cc502d20085633174f2d56a15d84640b00000602
noncomputable def c766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200179844471341) c766tll c766tlr
noncomputable def c766trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x74f2c021549a8640b0085526a74f7556a13d78641d55a84f5e6107556a13d78640b2158d84a6102c85636128b6106a15dd2e41d3da85774b801906a15dd2e74f2c85636128b61000020b56
noncomputable def c766trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf2d80085508f40b600215423cf2d200020c5740b480008315c000655a8505f40b780000200d231e0000080341d3c855a2e18019021568b8640b180000200c00060000d017
noncomputable def c766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 271919233796998) c766trl c766trr
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 271920454294830) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x55a84855a0085400080000c0000), (unpackWindows 17 3 6 0x1841d19075d3dd40b60f2d840b48f2d22d840019041d3cf74f2d231840b1902dd3cb000180000), c766t⟩
theorem c766tll_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tll.values = true := by
  decide +kernel
theorem c766tlr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlr.values = true := by
  decide +kernel
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200179844471341) c766tll c766tlr (by decide +kernel) c766tll_closed c766tlr_closed
theorem c766trl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trl.values = true := by
  decide +kernel
theorem c766trr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trr.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 271919233796998) c766trl c766trr (by decide +kernel) c766trl_closed c766trr_closed
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 271920454294830) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 4266319217
noncomputable def c767tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc303300ccc3fc300f0c0fc3000cc0cc30030c30c303c0c00030c00c03030fc0c3cc30
noncomputable def c767tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cdc033430cdf33c70cf1333c400cdfc3c430f13c3c4c0f1003c700f1f03c40cf1
noncomputable def c767tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c767tlll c767tllr
noncomputable def c767tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc080302c0c083c020300b0c02ff00830020000b00023f3340ccdc33343ccdff337f002
noncomputable def c767tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3c200f0b03c20f308ccc2f330bfcc20330830c2fc308c0c20030b00c2f030b0cc2
noncomputable def c767tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c767tlrl c767tlrr
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c767tll c767tlr
noncomputable def c767trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f8f33efccf8033e3f0fbfc3ec0cf80c3e3c0fbf03e000f833c23cf0bf3c2c00fb0c3e
noncomputable def c767trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc030300ccc033000ff3fe0000fc0030cff803fec0ff8fcfefc3f83cfeff3f8f3fe
noncomputable def c767trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c767trll c767trlr
noncomputable def c767trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3303c0c0fc303cc00f0003f000ff003cccc3f030c0cc30030f030330c0fc3033030fccc3
noncomputable def c767trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cccfc333ccccff033f00cf3033c0ccffcc3c330f3cc3cc30f00c3f030ff0c3c00cf
noncomputable def c767trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248847) c767trrl c767trrr
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 7 3 2 0x3f3c3f0cc00), c767t⟩
theorem c767tlll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlll.values = true := by
  decide +kernel
theorem c767tllr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tllr.values = true := by
  decide +kernel
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c767tlll c767tllr (by decide +kernel) c767tlll_closed c767tllr_closed
theorem c767tlrl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlrl.values = true := by
  decide +kernel
theorem c767tlrr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlrr.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c767tlrl c767tlrr (by decide +kernel) c767tlrl_closed c767tlrr_closed
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trll.values = true := by
  decide +kernel
theorem c767trlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trlr.values = true := by
  decide +kernel
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c767trll c767trlr (by decide +kernel) c767trll_closed c767trlr_closed
theorem c767trrl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trrl.values = true := by
  decide +kernel
theorem c767trrr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trrr.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248847) c767trrl c767trrr (by decide +kernel) c767trrl_closed c767trrr_closed
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 4266399217
noncomputable def c768tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6601119ada39719da340000000328100013b44a068e580088d000000000600cc58008898000119da260cc5c6768d0
noncomputable def c768tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6646765c60198000163a8e58000a225d1c0021718000006530201993b466b57474ed19ad33160000c080005a25302
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599608002989) c768tll c768tlr
noncomputable def c768trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32233b3372e8000100c0030003617000d3b4585e8e5da33a5a331688ce96a8e5a233a5a331768ce9698b30000403
noncomputable def c768trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72e93b45d3dcba011174f62e93b45d3dcba5a33b3b62e888cecedcba2233b3b62e968ceced8ba011174f
noncomputable def c768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 899889971) c768trl c768trr
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599680767430) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8ced68cd119ced1022200200018000), (unpackWindows 8 3 5 0x72e8c5d174700cca396662c0030000), c768t⟩
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tll.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlr.values = true := by
  decide +kernel
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599608002989) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768trl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trl.values = true := by
  decide +kernel
theorem c768trr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trr.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 899889971) c768trl c768trr (by decide +kernel) c768trl_closed c768trr_closed
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599680767430) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 4586263217
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080cdc33400203c70f100c0c3000c400d
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f033003c0cf3f0803ec3083c2cf08033
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 4586271217
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf00fb3c23f0b03330080cdc3340f100c0c30c3c43c2
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 4586279217
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b0cd000b0f100c0c3003c40cd
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c033cf08fc200fb033
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 4586295217
noncomputable def c772tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf2d87956a14040b61e55a8500b48c003795183123000de546000067956a1401902c00de5461840b003795180000000000c00b189000003003062400000c02440b00379518
noncomputable def c772tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x129100de55a2d3cb4837958cc401900de55a2d2d840379568b4c6100de55a2d0000156a15c6502c60000de252d291e55a8500c4a47956a140000000003140523060000de25
noncomputable def c772tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320062998618432) c772tlll c772tllr
noncomputable def c772tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1231255a857911902c00001808c48c55a857613cb4956a15e4502d255a857916102d56a15d86440b55a8576148c4837958cc5d3cb55a857611902d56a15d84b48c55a85761
noncomputable def c772tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x129106a15dd2e3cb49a85790c801906a15dd2e2d841a85774b8c6106a15dd2e0064000002c38f74f6a15dd2e312300000180800000031460200001a8571809074f6a15dd2e
noncomputable def c772tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 198513388422658) c772tlrl c772tlrr
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 284576176235313) c772tll c772tlr
noncomputable def c772trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1840b7958d84a9102de5636128c48c6a15d84a74f2de5636128640b7958d84a6102da857612a440b6a15d84a48c49a85790c9d3cb6a15d84a1902da8576128b48c6a15d84a
noncomputable def c772trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1840b0de5526a9102c379549aa441d55a84f5e74f2c379549a8640b0de5526a74f7556a13d78641d55a84f5e31231e5636128b61000378b563184000de2d59841d55a84f5e
noncomputable def c772trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 198515424286794) c772trll c772trlr
noncomputable def c772trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x102d200000c0f48c480000303d291079568b8640b180000240d23060000090300641e55a2e18b61079568b862d230000349e8f74f79568b8641d3de55a2e18c61079568b86
noncomputable def c772trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x102d80de5508f48c603795423cb4a455a8505f3129156a1417cf2d80de5508f3cb6156a1417d02d855a8505f3cb4800de315d02d200378c570001956a1417d231855a8505f
noncomputable def c772trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 25769857047) c772trrl c772trrr
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426657756271226) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 284577722917938) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x55a8400de7956837950000c0000), (unpackWindows 28 3 6 0x31290b4a491075841d19075d3dd48c6102d83cb61231240b48f2d24a440c6102d840019041d3cf74f31230b48c9102d840b1902dd3cb48c1902c6000180000), c772t⟩
theorem c772tlll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlll.values = true := by
  decide +kernel
theorem c772tllr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tllr.values = true := by
  decide +kernel
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320062998618432) c772tlll c772tllr (by decide +kernel) c772tlll_closed c772tllr_closed
theorem c772tlrl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlrl.values = true := by
  decide +kernel
theorem c772tlrr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlrr.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 198513388422658) c772tlrl c772tlrr (by decide +kernel) c772tlrl_closed c772tlrr_closed
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 284576176235313) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trll.values = true := by
  decide +kernel
theorem c772trlr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trlr.values = true := by
  decide +kernel
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 198515424286794) c772trll c772trlr (by decide +kernel) c772trll_closed c772trlr_closed
theorem c772trrl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trrl.values = true := by
  decide +kernel
theorem c772trrr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trrr.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 25769857047) c772trrl c772trrr (by decide +kernel) c772trrl_closed c772trrr_closed
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426657756271226) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 284577722917938) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 4586303217
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100337f3310ccc4f331003c7033130cc73030000c0303000cc7c331
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3308ccc23c30bf0c203308300200308000230337c0cdc000b00c2
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfec33f8f33e000f8333efccfb03c230f0bfcc20f308fcc200f0bc3c2
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cfc0c3cc30ff0c3c000ff003c00333f3fbfcfe300cc030f
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249026) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3c3f0cc00), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249026) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 4586319217
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f340f1c3c40cdf3c0ff000c0c3033c3ff0
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2ff0b0c20f0b3c2300bc023f37fcd00080c2
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30330cccffefff803333fbcfe30fbc3e03f83fe
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3ff0f033f0cf0c3f30f3ccff33003cf0f
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 4586343217
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fdc3f4c0203c70f100c0c30f0c4c3d
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33fcfec0cc0cf00fbc3ecf08fc2ff08cfe
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 4586351217
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0fd300b0f100c0c3003c40fd
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c03ecf08fc2ff08c3e
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 4586359217
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b0fdc00b0f100c0c3003c40fd
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033c033cf08fc200fb033
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 4586383217
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc20f0b3c230080fdc3f7c023fc43f1cfc40f100c0c30c3c7ff1
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc0ccffefff80cf0ff8cfef3fbc3e00f8c3e03fb3fe
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 4586391217
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf00fb3c23f0b03330080fdc3f40f100c0c30c3c43c2
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 4650247217
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0bc020f0b0f100c0c3103c4c02
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c0feff0803e30fb0fe
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 4906295217
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15c7ee6400326b8fc00000000ca05eb926b8fb000000000600d058009a98933a0026a620b926b8fb0
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a00001638000006530200018fdcc08d058000302dbd75c7ef24d05d71fbc95c9804d71d64ce8000302
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27918556205) c781tll c781tlr
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd5c7e17deb9000965782e4002595d9d3000048301a09ae17fa0b30000483000c000e05dfb7a6b85fedbd604d6588d058135962dbf75c7df79fb7e3f7dae86df8fdf6b806863f7dae34375c7df7a1b7a6b85fe
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590748516006) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b8fa6b8026a00240018000), (unpackWindows 13 3 5 0x499d3437b7ee0b93d7201a10dbdfb7ae4c3417b7ac0030000), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27918556205) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590748516006) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 4906319217
noncomputable def c782tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf0ff3c0ccf0f33c03cf0fc3c00cf0000c030f03c3c30cf0
noncomputable def c782tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f34f3f1fcfc403cd30fc7c3f1c03c403f1c0fc433f1
noncomputable def c782tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c782tlll c782tllr
noncomputable def c782tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0b03c230f0bc3c23c00bf0023cf37f3cd0c00803c2
noncomputable def c782tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f8ffc2fff08003e33f0bcfc2fcf080fc2c3f083fc2
noncomputable def c782tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c782tlrl c782tlrr
noncomputable def c782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c782tll c782tlr
noncomputable def c782trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfec33fb00fe3c3fbf0fe0fcfbff3efc0f80f3ec3cf800fe
noncomputable def c782trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cc3ffe3fffbfffefcff80ffeff3f833fe3cffb0ffe
noncomputable def c782trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c782trll c782trlr
noncomputable def c782trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3f0f3fc3fff0ff3ccc0f0f03ccf0f3333ccf0f0f
noncomputable def c782trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c03cfc0f3cc3cfc333ccccf3033fc0cf0333fcccf
noncomputable def c782trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c782trrl c782trrr
noncomputable def c782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c782trl c782trr
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 7 3 2 0x3f3c3f0cc00), c782t⟩
theorem c782tlll_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tlll.values = true := by
  decide +kernel
theorem c782tllr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tllr.values = true := by
  decide +kernel
theorem c782tll_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c782tlll c782tllr (by decide +kernel) c782tlll_closed c782tllr_closed
theorem c782tlrl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tlrl.values = true := by
  decide +kernel
theorem c782tlrr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tlrr.values = true := by
  decide +kernel
theorem c782tlr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c782tlrl c782tlrr (by decide +kernel) c782tlrl_closed c782tlrr_closed
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c782tll c782tlr (by decide +kernel) c782tll_closed c782tlr_closed
theorem c782trll_closed : every (GhostNGram.checkLocal c782M c782S 2) c782trll.values = true := by
  decide +kernel
theorem c782trlr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782trlr.values = true := by
  decide +kernel
theorem c782trl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c782trll c782trlr (by decide +kernel) c782trll_closed c782trlr_closed
theorem c782trrl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782trrl.values = true := by
  decide +kernel
theorem c782trrr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782trrr.values = true := by
  decide +kernel
theorem c782trr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c782trrl c782trrr (by decide +kernel) c782trrl_closed c782trrr_closed
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c782trl c782trr (by decide +kernel) c782trl_closed c782trr_closed
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 4906399217
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcc581319dd0000000ca040004f31281019804c66b5ebb800989800000000600cc5800989862ee00262600004679898
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbbd60002e98066000058ea3d60002e980000065302bbd604c6774cc580003027aee0000c080006625302
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2814681225693) c783tll c783tlr
noncomputable def c783trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x331698cef9aefa01317ce62ee04c5f38cca01317ce7d1e002571977780095c6019919e571a8fa01317ce
noncomputable def c783trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc98cf2cdf47a633a2f5dde98ce8bc0662633a2f5dcc000120c0030003617000d3cc585d947a633a2f
noncomputable def c783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1697317389443) c783trl c783trr
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737180091846) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x119e5319cf31026200240018000), (unpackWindows 14 3 5 0x1ebbb177bbe947d0cca2eef7d1eca3c0665deba3d6662c0030000), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2814681225693) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783trl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783trl.values = true := by
  decide +kernel
theorem c783trr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783trr.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1697317389443) c783trl c783trr (by decide +kernel) c783trl_closed c783trr_closed
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737180091846) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 3949447217
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0cfc33f3fec0f83fe300cfc20f0b3c2c3c4030c0c00f133c403e
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 4013447217
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc200080c2c3080f100c0031c0c70f1
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003f00f033c003cf08fc200f8c03
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 4269447237
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c0303c403000303c2
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 4269447257
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f8003300c002030803100c000c03c43c2
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 4269447277
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8003300c00200c000c03c43c2
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 4269447297
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003300c3c200c000c03c403e
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 4269447337
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c0303c403000303c2
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 4269447357
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f8003300c002030803100c000c03c43c2
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 4269447377
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8003300c00200c000c03c43c2
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 4269447397
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003300c3c200c000c03c403e
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 4269447457
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc233c70020f08c3103c403c00c3030c0f30f1
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cf333cc03303c0cf0ffb3fec0f80fec3f8003
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 4269447497
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c0303c403000f03c2
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 4269447557
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c0303c403000f03c2
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 4269447577
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c03e000cc0300080c200c003c03c43c2
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 4269447597
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3033cf030cf8c03030c0f10f0803c00c03300cf003e
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 4333495217
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c03003403003c43c2
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 4333575217
noncomputable def c800tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff000c703133c03f000c00f0c3c33f0
noncomputable def c800tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b3fd000b00200f703d0fc73f13fc43fd
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c800tll c800tlr
noncomputable def c800trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff80fec3f83fe3f0803e33083c2cf0b03e
noncomputable def c800trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf303c0cf300c00fc03f0cf
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c800t⟩
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tll.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tlr.values = true := by
  decide +kernel
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800trl.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800trr.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 4589463217
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00c40f100c0c30f0c30f1
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c03330cc00fcf08fc2030b0c20f0803e
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 4589471217
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f03e3f0803e30ccccd0f080f100c3c30c3c73c2
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 4589479217
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203370cd33340f100c0c30f0c30f1
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003f00f033c033cf08fc200f8c33
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 4589519217
noncomputable def c804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ff003c70f133c3cf000c0c30f0c0ff0
noncomputable def c804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f080c20f0b3c23f3400233343cdcf37002
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c804tll c804tlr
noncomputable def c804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf3330ffb3fec0f80fec3f8033
noncomputable def c804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf303c30fcc3f0cf
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c804t⟩
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tll.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tlr.values = true := by
  decide +kernel
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804trl.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804trr.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 4589543217
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00ccc33f03c03e33f8fc20f0b3c2ff0bcfe
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 4589551217
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33033c03ef0f8c3333f7cfd00c3c3003c43c2
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 4589559217
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ff03c0cf00f8033cf08fc2ff08c33
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 4589583217
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0b0020f083fdc3f4cfdcff4ff10fc73f103c403030c3c30c3c40fd
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf00cc3fecff80fe00fb03ec3f8c33
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 4589591217
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0cfc33f3fec0f83fe30ccfc20f0b3c2c3c4030f0c00f133f403e
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 4653447217
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc203c70f100c0c31f0c7002
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ff03c0cff3f803303fb0fe33f8c33
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 4909447237
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0f100c000c03303c2
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 4909447277
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c3303c403003303c2
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 4909447297
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc20f0b3c2000b3f13fc7002c3c70cc03c70f000c00f003303f1
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf30cf3fe00cf0fec0f80fe0ff800f
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
