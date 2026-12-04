import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c5493M : Machine 4 := unpackMachine4 21339847597
noncomputable def c5493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c5493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef0383f2f0cbf32f3cbff2
noncomputable def c5493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5493tll c5493tlr
noncomputable def c5493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333cccfcefc38ccef33bfce
noncomputable def c5493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f0fcfff3f0fccff
noncomputable def c5493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c5493trl c5493trr
noncomputable def c5493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c5493tl c5493tr
noncomputable def c5493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5493t⟩
theorem c5493tll_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493tll.values = true := by
  decide +kernel
theorem c5493tlr_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493tlr.values = true := by
  decide +kernel
theorem c5493tl_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5493tll c5493tlr (by decide +kernel) c5493tll_closed c5493tlr_closed
theorem c5493trl_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493trl.values = true := by
  decide +kernel
theorem c5493trr_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493trr.values = true := by
  decide +kernel
theorem c5493tr_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c5493trl c5493trr (by decide +kernel) c5493trl_closed c5493trr_closed
theorem c5493t_closed : every (GhostNGram.checkLocal c5493M c5493S 1) c5493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c5493tl c5493tr (by decide +kernel) c5493tl_closed c5493tr_closed
noncomputable def c5493 : VerifiedNonhalting4 := ⟨c5493M,
  GhostNGram.check_neverHalts c5493M c5493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5493t_closed)⟩
noncomputable def c5494M : Machine 4 := unpackMachine4 21349447597
noncomputable def c5494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc03c7cfc00c3c3c0ff03f2
noncomputable def c5494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5494t⟩
theorem c5494t_closed : every (GhostNGram.checkLocal c5494M c5494S 1) c5494t.values = true := by
  decide +kernel
noncomputable def c5494 : VerifiedNonhalting4 := ⟨c5494M,
  GhostNGram.check_neverHalts c5494M c5494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5494t_closed)⟩
noncomputable def c5495M : Machine 4 := unpackMachine4 21355847597
noncomputable def c5495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff0ccffefff83f333f83f2f0f80f100c03fcf0cbcfe
noncomputable def c5495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5495t⟩
theorem c5495t_closed : every (GhostNGram.checkLocal c5495M c5495S 1) c5495t.values = true := by
  decide +kernel
noncomputable def c5495 : VerifiedNonhalting4 := ⟨c5495M,
  GhostNGram.check_neverHalts c5495M c5495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5495t_closed)⟩
noncomputable def c5496M : Machine 4 := unpackMachine4 21359047597
noncomputable def c5496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc43fc00c03f033f0ffc
noncomputable def c5496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ff83f3f0ffcff
noncomputable def c5496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5496tl c5496tr
noncomputable def c5496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5496t⟩
theorem c5496tl_closed : every (GhostNGram.checkLocal c5496M c5496S 1) c5496tl.values = true := by
  decide +kernel
theorem c5496tr_closed : every (GhostNGram.checkLocal c5496M c5496S 1) c5496tr.values = true := by
  decide +kernel
theorem c5496t_closed : every (GhostNGram.checkLocal c5496M c5496S 1) c5496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5496tl c5496tr (by decide +kernel) c5496tl_closed c5496tr_closed
noncomputable def c5496 : VerifiedNonhalting4 := ⟨c5496M,
  GhostNGram.check_neverHalts c5496M c5496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5496t_closed)⟩
noncomputable def c5497M : Machine 4 := unpackMachine4 21765455277
noncomputable def c5497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc800e03c403003303cd
noncomputable def c5497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5497t⟩
theorem c5497t_closed : every (GhostNGram.checkLocal c5497M c5497S 1) c5497t.values = true := by
  decide +kernel
noncomputable def c5497 : VerifiedNonhalting4 := ⟨c5497M,
  GhostNGram.check_neverHalts c5497M c5497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5497t_closed)⟩
noncomputable def c5498M : Machine 4 := unpackMachine4 21781455277
noncomputable def c5498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc800e03c403003303cd
noncomputable def c5498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5498t⟩
theorem c5498t_closed : every (GhostNGram.checkLocal c5498M c5498S 1) c5498t.values = true := by
  decide +kernel
noncomputable def c5498 : VerifiedNonhalting4 := ⟨c5498M,
  GhostNGram.check_neverHalts c5498M c5498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5498t_closed)⟩
noncomputable def c5499M : Machine 4 := unpackMachine4 21813455277
noncomputable def c5499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03f83f200f83fe0fc43cc03c43f000c00f003303cd
noncomputable def c5499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5499t⟩
theorem c5499t_closed : every (GhostNGram.checkLocal c5499M c5499S 1) c5499t.values = true := by
  decide +kernel
noncomputable def c5499 : VerifiedNonhalting4 := ⟨c5499M,
  GhostNGram.check_neverHalts c5499M c5499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5499t_closed)⟩
noncomputable def c5500M : Machine 4 := unpackMachine4 21816655277
noncomputable def c5500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc803e03c403003303cd
noncomputable def c5500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5500t⟩
theorem c5500t_closed : every (GhostNGram.checkLocal c5500M c5500S 1) c5500t.values = true := by
  decide +kernel
noncomputable def c5500 : VerifiedNonhalting4 := ⟨c5500M,
  GhostNGram.check_neverHalts c5500M c5500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5500t_closed)⟩
noncomputable def c5501M : Machine 4 := unpackMachine4 21762255297
noncomputable def c5501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc803f03c403003303cd
noncomputable def c5501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5501t⟩
theorem c5501t_closed : every (GhostNGram.checkLocal c5501M c5501S 1) c5501t.values = true := by
  decide +kernel
noncomputable def c5501 : VerifiedNonhalting4 := ⟨c5501M,
  GhostNGram.check_neverHalts c5501M c5501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5501t_closed)⟩
noncomputable def c5502M : Machine 4 := unpackMachine4 21890255377
noncomputable def c5502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd0cc83cdcf34fcd03c70f100c00ccc33300d
noncomputable def c5502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccc3f30ccffcfc8ff23ccbf320fcbff2
noncomputable def c5502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5502tl c5502tr
noncomputable def c5502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5502t⟩
theorem c5502tl_closed : every (GhostNGram.checkLocal c5502M c5502S 1) c5502tl.values = true := by
  decide +kernel
theorem c5502tr_closed : every (GhostNGram.checkLocal c5502M c5502S 1) c5502tr.values = true := by
  decide +kernel
theorem c5502t_closed : every (GhostNGram.checkLocal c5502M c5502S 1) c5502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5502tl c5502tr (by decide +kernel) c5502tl_closed c5502tr_closed
noncomputable def c5502 : VerifiedNonhalting4 := ⟨c5502M,
  GhostNGram.check_neverHalts c5502M c5502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5502t_closed)⟩
noncomputable def c5503M : Machine 4 := unpackMachine4 21954255397
noncomputable def c5503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0cb3cdc3343cd3f340f1c3c40cc00c000cc3300cd
noncomputable def c5503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcf030c0f30330fc003c00f3f2c3c83f23fc8c03
noncomputable def c5503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5503tl c5503tr
noncomputable def c5503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5503t⟩
theorem c5503tl_closed : every (GhostNGram.checkLocal c5503M c5503S 1) c5503tl.values = true := by
  decide +kernel
theorem c5503tr_closed : every (GhostNGram.checkLocal c5503M c5503S 1) c5503tr.values = true := by
  decide +kernel
theorem c5503t_closed : every (GhostNGram.checkLocal c5503M c5503S 1) c5503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5503tl c5503tr (by decide +kernel) c5503tl_closed c5503tr_closed
noncomputable def c5503 : VerifiedNonhalting4 := ⟨c5503M,
  GhostNGram.check_neverHalts c5503M c5503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5503t_closed)⟩
noncomputable def c5504M : Machine 4 := unpackMachine4 22594255397
noncomputable def c5504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ccfc3f30cccf20fcbc330f34ccdf3340cc00c300c03c7c32
noncomputable def c5504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5504t⟩
theorem c5504t_closed : every (GhostNGram.checkLocal c5504M c5504S 1) c5504t.values = true := by
  decide +kernel
noncomputable def c5504 : VerifiedNonhalting4 := ⟨c5504M,
  GhostNGram.check_neverHalts c5504M c5504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5504t_closed)⟩
noncomputable def c5505M : Machine 4 := unpackMachine4 21765455477
noncomputable def c5505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f230383ce03c4cf100c303003f03cd
noncomputable def c5505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5505t⟩
theorem c5505t_closed : every (GhostNGram.checkLocal c5505M c5505S 1) c5505t.values = true := by
  decide +kernel
noncomputable def c5505 : VerifiedNonhalting4 := ⟨c5505M,
  GhostNGram.check_neverHalts c5505M c5505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5505t_closed)⟩
noncomputable def c5506M : Machine 4 := unpackMachine4 21784655477
noncomputable def c5506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2303800d00c00fc03c43cd
noncomputable def c5506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5506t⟩
theorem c5506t_closed : every (GhostNGram.checkLocal c5506M c5506S 1) c5506t.values = true := by
  decide +kernel
noncomputable def c5506 : VerifiedNonhalting4 := ⟨c5506M,
  GhostNGram.check_neverHalts c5506M c5506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5506t_closed)⟩
noncomputable def c5507M : Machine 4 := unpackMachine4 21791055477
noncomputable def c5507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc0e00fc3cd00c00fc03c43f2
noncomputable def c5507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5507t⟩
theorem c5507t_closed : every (GhostNGram.checkLocal c5507M c5507S 1) c5507t.values = true := by
  decide +kernel
noncomputable def c5507 : VerifiedNonhalting4 := ⟨c5507M,
  GhostNGram.check_neverHalts c5507M c5507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5507t_closed)⟩
noncomputable def c5508M : Machine 4 := unpackMachine4 21813455477
noncomputable def c5508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c3e03c403003f03cd
noncomputable def c5508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5508t⟩
theorem c5508t_closed : every (GhostNGram.checkLocal c5508M c5508S 1) c5508t.values = true := by
  decide +kernel
noncomputable def c5508 : VerifiedNonhalting4 := ⟨c5508M,
  GhostNGram.check_neverHalts c5508M c5508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5508t_closed)⟩
noncomputable def c5509M : Machine 4 := unpackMachine4 21819855477
noncomputable def c5509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03f83cd00c00fc03c43f2
noncomputable def c5509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5509t⟩
theorem c5509t_closed : every (GhostNGram.checkLocal c5509M c5509S 1) c5509t.values = true := by
  decide +kernel
noncomputable def c5509 : VerifiedNonhalting4 := ⟨c5509M,
  GhostNGram.check_neverHalts c5509M c5509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5509t_closed)⟩
noncomputable def c5510M : Machine 4 := unpackMachine4 21823055477
noncomputable def c5510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fccfe3ff8cff0fc83f10f343fc00c00fc03c4c3e
noncomputable def c5510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5510t⟩
theorem c5510t_closed : every (GhostNGram.checkLocal c5510M c5510S 1) c5510t.values = true := by
  decide +kernel
noncomputable def c5510 : VerifiedNonhalting4 := ⟨c5510M,
  GhostNGram.check_neverHalts c5510M c5510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5510t_closed)⟩
noncomputable def c5511M : Machine 4 := unpackMachine4 21890255497
noncomputable def c5511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33340f1c3c40cd03f30fc00c003cc0f3031
noncomputable def c5511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc0330ffc3f0fcb3f2cf34fcd33c8ff2
noncomputable def c5511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5511tl c5511tr
noncomputable def c5511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5511t⟩
theorem c5511tl_closed : every (GhostNGram.checkLocal c5511M c5511S 1) c5511tl.values = true := by
  decide +kernel
theorem c5511tr_closed : every (GhostNGram.checkLocal c5511M c5511S 1) c5511tr.values = true := by
  decide +kernel
theorem c5511t_closed : every (GhostNGram.checkLocal c5511M c5511S 1) c5511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5511tl c5511tr (by decide +kernel) c5511tl_closed c5511tr_closed
noncomputable def c5511 : VerifiedNonhalting4 := ⟨c5511M,
  GhostNGram.check_neverHalts c5511M c5511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5511t_closed)⟩
noncomputable def c5512M : Machine 4 := unpackMachine4 21954255497
noncomputable def c5512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3c40cdc3370fc00c003c03f00f1
noncomputable def c5512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300cc3f33ff3f23f370320fc8ff2
noncomputable def c5512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5512tl c5512tr
noncomputable def c5512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5512t⟩
theorem c5512tl_closed : every (GhostNGram.checkLocal c5512M c5512S 1) c5512tl.values = true := by
  decide +kernel
theorem c5512tr_closed : every (GhostNGram.checkLocal c5512M c5512S 1) c5512tr.values = true := by
  decide +kernel
theorem c5512t_closed : every (GhostNGram.checkLocal c5512M c5512S 1) c5512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5512tl c5512tr (by decide +kernel) c5512tl_closed c5512tr_closed
noncomputable def c5512 : VerifiedNonhalting4 := ⟨c5512M,
  GhostNGram.check_neverHalts c5512M c5512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5512t_closed)⟩
noncomputable def c5513M : Machine 4 := unpackMachine4 22018255497
noncomputable def c5513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cdc3f00f100c003c03f30f1
noncomputable def c5513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300cc3f33fc0030fcb3f23fcb003
noncomputable def c5513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5513tl c5513tr
noncomputable def c5513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5513t⟩
theorem c5513tl_closed : every (GhostNGram.checkLocal c5513M c5513S 1) c5513tl.values = true := by
  decide +kernel
theorem c5513tr_closed : every (GhostNGram.checkLocal c5513M c5513S 1) c5513tr.values = true := by
  decide +kernel
theorem c5513t_closed : every (GhostNGram.checkLocal c5513M c5513S 1) c5513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5513tl c5513tr (by decide +kernel) c5513tl_closed c5513tr_closed
noncomputable def c5513 : VerifiedNonhalting4 := ⟨c5513M,
  GhostNGram.check_neverHalts c5513M c5513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5513t_closed)⟩
noncomputable def c5514M : Machine 4 := unpackMachine4 22594255497
noncomputable def c5514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0fc8c33f0cc0cd0f340fc00c003c03c7c32
noncomputable def c5514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5514t⟩
theorem c5514t_closed : every (GhostNGram.checkLocal c5514M c5514S 1) c5514t.values = true := by
  decide +kernel
noncomputable def c5514 : VerifiedNonhalting4 := ⟨c5514M,
  GhostNGram.check_neverHalts c5514M c5514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5514t_closed)⟩
noncomputable def c5515M : Machine 4 := unpackMachine4 21765471257
noncomputable def c5515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0fc800e03380cd0f3403100c000c03c40f2
noncomputable def c5515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5515t⟩
theorem c5515t_closed : every (GhostNGram.checkLocal c5515M c5515S 1) c5515t.values = true := by
  decide +kernel
noncomputable def c5515 : VerifiedNonhalting4 := ⟨c5515M,
  GhostNGram.check_neverHalts c5515M c5515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5515t_closed)⟩
noncomputable def c5516M : Machine 4 := unpackMachine4 21765471457
noncomputable def c5516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f203380f100c003c30c43cd
noncomputable def c5516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5516t⟩
theorem c5516t_closed : every (GhostNGram.checkLocal c5516M c5516S 1) c5516t.values = true := by
  decide +kernel
noncomputable def c5516 : VerifiedNonhalting4 := ⟨c5516M,
  GhostNGram.check_neverHalts c5516M c5516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5516t_closed)⟩
noncomputable def c5517M : Machine 4 := unpackMachine4 21832671217
noncomputable def c5517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3400d03340f100c303000c4cf1
noncomputable def c5517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc0330fc0ce03c83f200383ce
noncomputable def c5517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5517tl c5517tr
noncomputable def c5517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5517t⟩
theorem c5517tl_closed : every (GhostNGram.checkLocal c5517M c5517S 1) c5517tl.values = true := by
  decide +kernel
theorem c5517tr_closed : every (GhostNGram.checkLocal c5517M c5517S 1) c5517tr.values = true := by
  decide +kernel
theorem c5517t_closed : every (GhostNGram.checkLocal c5517M c5517S 1) c5517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5517tl c5517tr (by decide +kernel) c5517tl_closed c5517tr_closed
noncomputable def c5517 : VerifiedNonhalting4 := ⟨c5517M,
  GhostNGram.check_neverHalts c5517M c5517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5517t_closed)⟩
noncomputable def c5518M : Machine 4 := unpackMachine4 22472671217
noncomputable def c5518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd00c83cdc334ccdcf370f1003403100c3c3003c40cd
noncomputable def c5518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc338c3330fc00ec03b3f2c3c83f23fc80ce
noncomputable def c5518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5518tl c5518tr
noncomputable def c5518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5518t⟩
theorem c5518tl_closed : every (GhostNGram.checkLocal c5518M c5518S 1) c5518tl.values = true := by
  decide +kernel
theorem c5518tr_closed : every (GhostNGram.checkLocal c5518M c5518S 1) c5518tr.values = true := by
  decide +kernel
theorem c5518t_closed : every (GhostNGram.checkLocal c5518M c5518S 1) c5518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5518tl c5518tr (by decide +kernel) c5518tl_closed c5518tr_closed
noncomputable def c5518 : VerifiedNonhalting4 := ⟨c5518M,
  GhostNGram.check_neverHalts c5518M c5518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5518t_closed)⟩
noncomputable def c5519M : Machine 4 := unpackMachine4 21835871217
noncomputable def c5519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccff00380ce0f383cd00c80f100c303033c43f2
noncomputable def c5519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5519t⟩
theorem c5519t_closed : every (GhostNGram.checkLocal c5519M c5519S 1) c5519t.values = true := by
  decide +kernel
noncomputable def c5519 : VerifiedNonhalting4 := ⟨c5519M,
  GhostNGram.check_neverHalts c5519M c5519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5519t_closed)⟩
noncomputable def c5520M : Machine 4 := unpackMachine4 22475871217
noncomputable def c5520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f373cd3f370f100c3c3003c4ccd
noncomputable def c5520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc338c3333ff00ecfc8ff200380ce
noncomputable def c5520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5520tl c5520tr
noncomputable def c5520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5520t⟩
theorem c5520tl_closed : every (GhostNGram.checkLocal c5520M c5520S 1) c5520tl.values = true := by
  decide +kernel
theorem c5520tr_closed : every (GhostNGram.checkLocal c5520M c5520S 1) c5520tr.values = true := by
  decide +kernel
theorem c5520t_closed : every (GhostNGram.checkLocal c5520M c5520S 1) c5520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5520tl c5520tr (by decide +kernel) c5520tl_closed c5520tr_closed
noncomputable def c5520 : VerifiedNonhalting4 := ⟨c5520M,
  GhostNGram.check_neverHalts c5520M c5520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5520t_closed)⟩
noncomputable def c5521M : Machine 4 := unpackMachine4 21775071217
noncomputable def c5521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff033803f0f3403003c43f2
noncomputable def c5521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5521t⟩
theorem c5521t_closed : every (GhostNGram.checkLocal c5521M c5521S 1) c5521t.values = true := by
  decide +kernel
noncomputable def c5521 : VerifiedNonhalting4 := ⟨c5521M,
  GhostNGram.check_neverHalts c5521M c5521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5521t_closed)⟩
noncomputable def c5522M : Machine 4 := unpackMachine4 21797471257
noncomputable def c5522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf340cdc334ccdc0c40f100c0c3030330f1
noncomputable def c5522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0fec3fbc3f3fc803e33c83f2cfcb03e
noncomputable def c5522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5522tl c5522tr
noncomputable def c5522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5522t⟩
theorem c5522tl_closed : every (GhostNGram.checkLocal c5522M c5522S 1) c5522tl.values = true := by
  decide +kernel
theorem c5522tr_closed : every (GhostNGram.checkLocal c5522M c5522S 1) c5522tr.values = true := by
  decide +kernel
theorem c5522t_closed : every (GhostNGram.checkLocal c5522M c5522S 1) c5522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5522tl c5522tr (by decide +kernel) c5522tl_closed c5522tr_closed
noncomputable def c5522 : VerifiedNonhalting4 := ⟨c5522M,
  GhostNGram.check_neverHalts c5522M c5522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5522t_closed)⟩
noncomputable def c5523M : Machine 4 := unpackMachine4 21797471457
noncomputable def c5523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe33fc3f203f8cfef0c40f100c0c3cf0f03cd
noncomputable def c5523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5523t⟩
theorem c5523t_closed : every (GhostNGram.checkLocal c5523M c5523S 1) c5523t.values = true := by
  decide +kernel
noncomputable def c5523 : VerifiedNonhalting4 := ⟨c5523M,
  GhostNGram.check_neverHalts c5523M c5523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5523t_closed)⟩
noncomputable def c5524M : Machine 4 := unpackMachine4 21864671217
noncomputable def c5524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34c0d33343cd03c70f100c303030c4cf1
noncomputable def c5524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fecff8c03c0f80fe0fcb3f23fcb0fe
noncomputable def c5524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5524tl c5524tr
noncomputable def c5524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5524t⟩
theorem c5524tl_closed : every (GhostNGram.checkLocal c5524M c5524S 1) c5524tl.values = true := by
  decide +kernel
theorem c5524tr_closed : every (GhostNGram.checkLocal c5524M c5524S 1) c5524tr.values = true := by
  decide +kernel
theorem c5524t_closed : every (GhostNGram.checkLocal c5524M c5524S 1) c5524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5524tl c5524tr (by decide +kernel) c5524tl_closed c5524tr_closed
noncomputable def c5524 : VerifiedNonhalting4 := ⟨c5524M,
  GhostNGram.check_neverHalts c5524M c5524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5524t_closed)⟩
noncomputable def c5525M : Machine 4 := unpackMachine4 22504671217
noncomputable def c5525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cd03c70f100c3c3030c4c0d
noncomputable def c5525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc3f8c3333ff03e0fcb3f23fc80fe
noncomputable def c5525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5525tl c5525tr
noncomputable def c5525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5525t⟩
theorem c5525tl_closed : every (GhostNGram.checkLocal c5525M c5525S 1) c5525tl.values = true := by
  decide +kernel
theorem c5525tr_closed : every (GhostNGram.checkLocal c5525M c5525S 1) c5525tr.values = true := by
  decide +kernel
theorem c5525t_closed : every (GhostNGram.checkLocal c5525M c5525S 1) c5525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5525tl c5525tr (by decide +kernel) c5525tl_closed c5525tr_closed
noncomputable def c5525 : VerifiedNonhalting4 := ⟨c5525M,
  GhostNGram.check_neverHalts c5525M c5525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5525t_closed)⟩
noncomputable def c5526M : Machine 4 := unpackMachine4 21867871217
noncomputable def c5526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0f37c320fc8cf100c303003c7cf1
noncomputable def c5526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffef00c3fe03f8cfef3f8ffe
noncomputable def c5526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5526tl c5526tr
noncomputable def c5526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5526t⟩
theorem c5526tl_closed : every (GhostNGram.checkLocal c5526M c5526S 1) c5526tl.values = true := by
  decide +kernel
theorem c5526tr_closed : every (GhostNGram.checkLocal c5526M c5526S 1) c5526tr.values = true := by
  decide +kernel
theorem c5526t_closed : every (GhostNGram.checkLocal c5526M c5526S 1) c5526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5526tl c5526tr (by decide +kernel) c5526tl_closed c5526tr_closed
noncomputable def c5526 : VerifiedNonhalting4 := ⟨c5526M,
  GhostNGram.check_neverHalts c5526M c5526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5526t_closed)⟩
noncomputable def c5527M : Machine 4 := unpackMachine4 22507871217
noncomputable def c5527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd30c83cdcf34fcdc3c4ccd00c3c3003c7ccd
noncomputable def c5527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0fec3fbc33ffcb03e0fcb3f23fc8c3e
noncomputable def c5527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5527tl c5527tr
noncomputable def c5527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5527t⟩
theorem c5527tl_closed : every (GhostNGram.checkLocal c5527M c5527S 1) c5527tl.values = true := by
  decide +kernel
theorem c5527tr_closed : every (GhostNGram.checkLocal c5527M c5527S 1) c5527tr.values = true := by
  decide +kernel
theorem c5527t_closed : every (GhostNGram.checkLocal c5527M c5527S 1) c5527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5527tl c5527tr (by decide +kernel) c5527tl_closed c5527tr_closed
noncomputable def c5527 : VerifiedNonhalting4 := ⟨c5527M,
  GhostNGram.check_neverHalts c5527M c5527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5527t_closed)⟩
noncomputable def c5528M : Machine 4 := unpackMachine4 21871071217
noncomputable def c5528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc3fe00f80fe300c0cd0f340f100c303033c43f2
noncomputable def c5528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5528t⟩
theorem c5528t_closed : every (GhostNGram.checkLocal c5528M c5528S 1) c5528t.values = true := by
  decide +kernel
noncomputable def c5528 : VerifiedNonhalting4 := ⟨c5528M,
  GhostNGram.check_neverHalts c5528M c5528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5528t_closed)⟩
noncomputable def c5529M : Machine 4 := unpackMachine4 22511071217
noncomputable def c5529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cdc3c40cd00c3c3003c70cd
noncomputable def c5529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3330fccffc0f80fecfc8ff200fb0fe
noncomputable def c5529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5529tl c5529tr
noncomputable def c5529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5529t⟩
theorem c5529tl_closed : every (GhostNGram.checkLocal c5529M c5529S 1) c5529tl.values = true := by
  decide +kernel
theorem c5529tr_closed : every (GhostNGram.checkLocal c5529M c5529S 1) c5529tr.values = true := by
  decide +kernel
theorem c5529t_closed : every (GhostNGram.checkLocal c5529M c5529S 1) c5529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5529tl c5529tr (by decide +kernel) c5529tl_closed c5529tr_closed
noncomputable def c5529 : VerifiedNonhalting4 := ⟨c5529M,
  GhostNGram.check_neverHalts c5529M c5529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5529t_closed)⟩
noncomputable def c5530M : Machine 4 := unpackMachine4 21826311237
noncomputable def c5530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccbcf3203cc8c3cdf0f370f3200f3400f1c03c4c0cc000c3000cf033303cd
noncomputable def c5530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcf3c30cf0f33c3fcf0f03f230fcbff32cfcc8ff3200fcbc3f2
noncomputable def c5530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c5530tl c5530tr
noncomputable def c5530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5530t⟩
theorem c5530tl_closed : every (GhostNGram.checkLocal c5530M c5530S 2) c5530tl.values = true := by
  decide +kernel
theorem c5530tr_closed : every (GhostNGram.checkLocal c5530M c5530S 2) c5530tr.values = true := by
  decide +kernel
theorem c5530t_closed : every (GhostNGram.checkLocal c5530M c5530S 2) c5530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c5530tl c5530tr (by decide +kernel) c5530tl_closed c5530tr_closed
noncomputable def c5530 : VerifiedNonhalting4 := ⟨c5530M,
  GhostNGram.check_neverHalts c5530M c5530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5530t_closed)⟩
noncomputable def c5531M : Machine 4 := unpackMachine4 21826311337
noncomputable def c5531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfc333fc3f20f34332330c0f1c3333ccc03003030c0f30cc300cd
noncomputable def c5531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5531t⟩
theorem c5531t_closed : every (GhostNGram.checkLocal c5531M c5531S 1) c5531t.values = true := by
  decide +kernel
noncomputable def c5531 : VerifiedNonhalting4 := ⟨c5531M,
  GhostNGram.check_neverHalts c5531M c5531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5531t_closed)⟩
noncomputable def c5532M : Machine 4 := unpackMachine4 21826311537
noncomputable def c5532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff330c3320fc8fc303c70fccff0ff000c0cf0c0f03cd
noncomputable def c5532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5532t⟩
theorem c5532t_closed : every (GhostNGram.checkLocal c5532M c5532S 1) c5532t.values = true := by
  decide +kernel
noncomputable def c5532 : VerifiedNonhalting4 := ⟨c5532M,
  GhostNGram.check_neverHalts c5532M c5532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5532t_closed)⟩
noncomputable def c5533M : Machine 4 := unpackMachine4 21826311597
noncomputable def c5533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cc33f0c0f10f370fc00c303ccff0332
noncomputable def c5533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5533t⟩
theorem c5533t_closed : every (GhostNGram.checkLocal c5533M c5533S 1) c5533t.values = true := by
  decide +kernel
noncomputable def c5533 : VerifiedNonhalting4 := ⟨c5533M,
  GhostNGram.check_neverHalts c5533M c5533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5533t_closed)⟩
noncomputable def c5534M : Machine 4 := unpackMachine4 21973511217
noncomputable def c5534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfc333ff3cecc3b0ce330c3f20f3433203c403030c0f30033700e
noncomputable def c5534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5534t⟩
theorem c5534t_closed : every (GhostNGram.checkLocal c5534M c5534S 1) c5534t.values = true := by
  decide +kernel
noncomputable def c5534 : VerifiedNonhalting4 := ⟨c5534M,
  GhostNGram.check_neverHalts c5534M c5534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5534t_closed)⟩
noncomputable def c5535M : Machine 4 := unpackMachine4 22005511217
noncomputable def c5535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff330f0fecff8fc30fc83cd0cc8ff000c0cf003c703e
noncomputable def c5535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5535t⟩
theorem c5535t_closed : every (GhostNGram.checkLocal c5535M c5535S 1) c5535t.values = true := by
  decide +kernel
noncomputable def c5535 : VerifiedNonhalting4 := ⟨c5535M,
  GhostNGram.check_neverHalts c5535M c5535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5535t_closed)⟩
noncomputable def c5536M : Machine 4 := unpackMachine4 22037511217
noncomputable def c5536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83cd0cc8cf100c033003c4ff1
noncomputable def c5536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff33f330cfc3c0ff0ff
noncomputable def c5536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5536tl c5536tr
noncomputable def c5536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5536t⟩
theorem c5536tl_closed : every (GhostNGram.checkLocal c5536M c5536S 1) c5536tl.values = true := by
  decide +kernel
theorem c5536tr_closed : every (GhostNGram.checkLocal c5536M c5536S 1) c5536tr.values = true := by
  decide +kernel
theorem c5536t_closed : every (GhostNGram.checkLocal c5536M c5536S 1) c5536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5536tl c5536tr (by decide +kernel) c5536tl_closed c5536tr_closed
noncomputable def c5536 : VerifiedNonhalting4 := ⟨c5536M,
  GhostNGram.check_neverHalts c5536M c5536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5536t_closed)⟩
noncomputable def c5537M : Machine 4 := unpackMachine4 22069511217
noncomputable def c5537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ff10f34cf100c03f003c43f1
noncomputable def c5537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff03f0ff8cc33f0f0ff
noncomputable def c5537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5537tl c5537tr
noncomputable def c5537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5537t⟩
theorem c5537tl_closed : every (GhostNGram.checkLocal c5537M c5537S 1) c5537tl.values = true := by
  decide +kernel
theorem c5537tr_closed : every (GhostNGram.checkLocal c5537M c5537S 1) c5537tr.values = true := by
  decide +kernel
theorem c5537t_closed : every (GhostNGram.checkLocal c5537M c5537S 1) c5537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5537tl c5537tr (by decide +kernel) c5537tl_closed c5537tr_closed
noncomputable def c5537 : VerifiedNonhalting4 := ⟨c5537M,
  GhostNGram.check_neverHalts c5537M c5537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5537t_closed)⟩
noncomputable def c5538M : Machine 4 := unpackMachine4 22466311337
noncomputable def c5538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3f20f3433233cffccfc33cccf0300300030c0c3c300f1
noncomputable def c5538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5538t⟩
theorem c5538t_closed : every (GhostNGram.checkLocal c5538M c5538S 1) c5538t.values = true := by
  decide +kernel
noncomputable def c5538 : VerifiedNonhalting4 := ⟨c5538M,
  GhostNGram.check_neverHalts c5538M c5538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5538t_closed)⟩
noncomputable def c5539M : Machine 4 := unpackMachine4 22466311397
noncomputable def c5539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff30fc8cf330fc3cd03c40cdf330030f033f0cff30332
noncomputable def c5539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5539t⟩
theorem c5539t_closed : every (GhostNGram.checkLocal c5539M c5539S 1) c5539t.values = true := by
  decide +kernel
noncomputable def c5539 : VerifiedNonhalting4 := ⟨c5539M,
  GhostNGram.check_neverHalts c5539M c5539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5539t_closed)⟩
noncomputable def c5540M : Machine 4 := unpackMachine4 22466311537
noncomputable def c5540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c5540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fc3f20fc43cd0cc8cf3
noncomputable def c5540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5540tl c5540tr
noncomputable def c5540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5540t⟩
theorem c5540tl_closed : every (GhostNGram.checkLocal c5540M c5540S 1) c5540tl.values = true := by
  decide +kernel
theorem c5540tr_closed : every (GhostNGram.checkLocal c5540M c5540S 1) c5540tr.values = true := by
  decide +kernel
theorem c5540t_closed : every (GhostNGram.checkLocal c5540M c5540S 1) c5540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5540tl c5540tr (by decide +kernel) c5540tl_closed c5540tr_closed
noncomputable def c5540 : VerifiedNonhalting4 := ⟨c5540M,
  GhostNGram.check_neverHalts c5540M c5540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5540t_closed)⟩
noncomputable def c5541M : Machine 4 := unpackMachine4 22466311597
noncomputable def c5541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cf33fcc0f10f37cfc00c3c3cfff0332
noncomputable def c5541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5541t⟩
theorem c5541t_closed : every (GhostNGram.checkLocal c5541M c5541S 1) c5541t.values = true := by
  decide +kernel
noncomputable def c5541 : VerifiedNonhalting4 := ⟨c5541M,
  GhostNGram.check_neverHalts c5541M c5541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5541t_closed)⟩
noncomputable def c5542M : Machine 4 := unpackMachine4 22565511217
noncomputable def c5542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340f1f034ccdf3c0ff000c3c3033c3ff0
noncomputable def c5542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff30f833eff343320fc8f3e
noncomputable def c5542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5542tl c5542tr
noncomputable def c5542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5542t⟩
theorem c5542tl_closed : every (GhostNGram.checkLocal c5542M c5542S 1) c5542tl.values = true := by
  decide +kernel
theorem c5542tr_closed : every (GhostNGram.checkLocal c5542M c5542S 1) c5542tr.values = true := by
  decide +kernel
theorem c5542t_closed : every (GhostNGram.checkLocal c5542M c5542S 1) c5542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5542tl c5542tr (by decide +kernel) c5542tl_closed c5542tr_closed
noncomputable def c5542 : VerifiedNonhalting4 := ⟨c5542M,
  GhostNGram.check_neverHalts c5542M c5542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5542t_closed)⟩
noncomputable def c5543M : Machine 4 := unpackMachine4 22661511217
noncomputable def c5543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233343cd3f340f100c00f00fc03f1
noncomputable def c5543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0c38cf33fcccff
noncomputable def c5543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5543tl c5543tr
noncomputable def c5543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5543t⟩
theorem c5543tl_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543tl.values = true := by
  decide +kernel
theorem c5543tr_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543tr.values = true := by
  decide +kernel
theorem c5543t_closed : every (GhostNGram.checkLocal c5543M c5543S 1) c5543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5543tl c5543tr (by decide +kernel) c5543tl_closed c5543tr_closed
noncomputable def c5543 : VerifiedNonhalting4 := ⟨c5543M,
  GhostNGram.check_neverHalts c5543M c5543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5543t_closed)⟩
noncomputable def c5544M : Machine 4 := unpackMachine4 22677511217
noncomputable def c5544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f3fcfc3f33fc30e0cc83f20f3403003c4ccd3f34cf3
noncomputable def c5544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5544t⟩
theorem c5544t_closed : every (GhostNGram.checkLocal c5544M c5544S 1) c5544t.values = true := by
  decide +kernel
noncomputable def c5544 : VerifiedNonhalting4 := ⟨c5544M,
  GhostNGram.check_neverHalts c5544M c5544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5544t_closed)⟩
noncomputable def c5545M : Machine 4 := unpackMachine4 22709511217
noncomputable def c5545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20f34fcd0cc83f100c00f003c4ccd
noncomputable def c5545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f33ccff3f0fccff
noncomputable def c5545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c5545tl c5545tr
noncomputable def c5545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5545t⟩
theorem c5545tl_closed : every (GhostNGram.checkLocal c5545M c5545S 1) c5545tl.values = true := by
  decide +kernel
theorem c5545tr_closed : every (GhostNGram.checkLocal c5545M c5545S 1) c5545tr.values = true := by
  decide +kernel
theorem c5545t_closed : every (GhostNGram.checkLocal c5545M c5545S 1) c5545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c5545tl c5545tr (by decide +kernel) c5545tl_closed c5545tr_closed
noncomputable def c5545 : VerifiedNonhalting4 := ⟨c5545M,
  GhostNGram.check_neverHalts c5545M c5545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5545t_closed)⟩
noncomputable def c5546M : Machine 4 := unpackMachine4 21954319217
noncomputable def c5546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc30330fccff0f340f200c00f103343f2
noncomputable def c5546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5546t⟩
theorem c5546t_closed : every (GhostNGram.checkLocal c5546M c5546S 1) c5546t.values = true := by
  decide +kernel
noncomputable def c5546 : VerifiedNonhalting4 := ⟨c5546M,
  GhostNGram.check_neverHalts c5546M c5546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5546t_closed)⟩
noncomputable def c5547M : Machine 4 := unpackMachine4 22594319217
noncomputable def c5547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fc33f33fcff233c83f20f3403003c4ccd3f34333
noncomputable def c5547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5547t⟩
theorem c5547t_closed : every (GhostNGram.checkLocal c5547M c5547S 1) c5547t.values = true := by
  decide +kernel
noncomputable def c5547 : VerifiedNonhalting4 := ⟨c5547M,
  GhostNGram.check_neverHalts c5547M c5547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5547t_closed)⟩
noncomputable def c5548M : Machine 4 := unpackMachine4 22658319217
noncomputable def c5548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fc33f33fccf30fc83330f3403003c4ccd3f34ff3
noncomputable def c5548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5548t⟩
theorem c5548t_closed : every (GhostNGram.checkLocal c5548M c5548S 1) c5548t.values = true := by
  decide +kernel
noncomputable def c5548 : VerifiedNonhalting4 := ⟨c5548M,
  GhostNGram.check_neverHalts c5548M c5548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5548t_closed)⟩
noncomputable def c5549M : Machine 4 := unpackMachine4 21762335237
noncomputable def c5549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff233ff3f2fff43f23fcb3fdc3c43fdf330030c030ccc03c4ffd
noncomputable def c5549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5549t⟩
theorem c5549t_closed : every (GhostNGram.checkLocal c5549M c5549S 1) c5549t.values = true := by
  decide +kernel
noncomputable def c5549 : VerifiedNonhalting4 := ⟨c5549M,
  GhostNGram.check_neverHalts c5549M c5549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5549t_closed)⟩
noncomputable def c5550M : Machine 4 := unpackMachine4 21765535277
noncomputable def c5550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff00e33fcff20fcb3f2ffc8ffd0ff73fd03c40303333cccc3c7ffd
noncomputable def c5550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5550t⟩
theorem c5550t_closed : every (GhostNGram.checkLocal c5550M c5550S 1) c5550t.values = true := by
  decide +kernel
noncomputable def c5550 : VerifiedNonhalting4 := ⟨c5550M,
  GhostNGram.check_neverHalts c5550M c5550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5550t_closed)⟩
noncomputable def c5551M : Machine 4 := unpackMachine4 21813535277
noncomputable def c5551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2c0f80f100c0cf033303fd
noncomputable def c5551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5551t⟩
theorem c5551t_closed : every (GhostNGram.checkLocal c5551M c5551S 1) c5551t.values = true := by
  decide +kernel
noncomputable def c5551 : VerifiedNonhalting4 := ⟨c5551M,
  GhostNGram.check_neverHalts c5551M c5551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5551t_closed)⟩
noncomputable def c5552M : Machine 4 := unpackMachine4 21816735277
noncomputable def c5552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffcff8cffc3f83f2c0f83fe3fc4cf10fc4fcc00c0ccc03c43fd
noncomputable def c5552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5552t⟩
theorem c5552t_closed : every (GhostNGram.checkLocal c5552M c5552S 1) c5552t.values = true := by
  decide +kernel
noncomputable def c5552 : VerifiedNonhalting4 := ⟨c5552M,
  GhostNGram.check_neverHalts c5552M c5552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5552t_closed)⟩
noncomputable def c5553M : Machine 4 := unpackMachine4 21765535297
noncomputable def c5553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f33fc3f20f3803f03c4cf100c00cc33303fd
noncomputable def c5553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5553t⟩
theorem c5553t_closed : every (GhostNGram.checkLocal c5553M c5553S 1) c5553t.values = true := by
  decide +kernel
noncomputable def c5553 : VerifiedNonhalting4 := ⟨c5553M,
  GhostNGram.check_neverHalts c5553M c5553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5553t_closed)⟩
noncomputable def c5554M : Machine 4 := unpackMachine4 21775135297
noncomputable def c5554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f13fc40f100c0ccc3f30cf1
noncomputable def c5554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff0f3b03f03fccff
noncomputable def c5554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5554tl c5554tr
noncomputable def c5554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5554t⟩
theorem c5554tl_closed : every (GhostNGram.checkLocal c5554M c5554S 1) c5554tl.values = true := by
  decide +kernel
theorem c5554tr_closed : every (GhostNGram.checkLocal c5554M c5554S 1) c5554tr.values = true := by
  decide +kernel
theorem c5554t_closed : every (GhostNGram.checkLocal c5554M c5554S 1) c5554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5554tl c5554tr (by decide +kernel) c5554tl_closed c5554tr_closed
noncomputable def c5554 : VerifiedNonhalting4 := ⟨c5554M,
  GhostNGram.check_neverHalts c5554M c5554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5554t_closed)⟩
noncomputable def c5555M : Machine 4 := unpackMachine4 21781535297
noncomputable def c5555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff33f0f3b03fc3fc3fd33c4ff13f300300cc0ccc03c43f2
noncomputable def c5555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5555t⟩
theorem c5555t_closed : every (GhostNGram.checkLocal c5555M c5555S 1) c5555t.values = true := by
  decide +kernel
noncomputable def c5555 : VerifiedNonhalting4 := ⟨c5555M,
  GhostNGram.check_neverHalts c5555M c5555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5555t_closed)⟩
noncomputable def c5556M : Machine 4 := unpackMachine4 21797535297
noncomputable def c5556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc83fec0fccf100c0ccc03c43fd
noncomputable def c5556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5556t⟩
theorem c5556t_closed : every (GhostNGram.checkLocal c5556M c5556S 1) c5556t.values = true := by
  decide +kernel
noncomputable def c5556 : VerifiedNonhalting4 := ⟨c5556M,
  GhostNGram.check_neverHalts c5556M c5556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5556t_closed)⟩
noncomputable def c5557M : Machine 4 := unpackMachine4 21807135297
noncomputable def c5557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc83fec0fccf100c0ccc03c43fd
noncomputable def c5557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5557t⟩
theorem c5557t_closed : every (GhostNGram.checkLocal c5557M c5557S 1) c5557t.values = true := by
  decide +kernel
noncomputable def c5557 : VerifiedNonhalting4 := ⟨c5557M,
  GhostNGram.check_neverHalts c5557M c5557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5557t_closed)⟩
noncomputable def c5558M : Machine 4 := unpackMachine4 21813535297
noncomputable def c5558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f0fc83fec3fcff133c43f13f300300fc0ccc03c43fd
noncomputable def c5558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5558t⟩
theorem c5558t_closed : every (GhostNGram.checkLocal c5558M c5558S 1) c5558t.values = true := by
  decide +kernel
noncomputable def c5558 : VerifiedNonhalting4 := ⟨c5558M,
  GhostNGram.check_neverHalts c5558M c5558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5558t_closed)⟩
noncomputable def c5559M : Machine 4 := unpackMachine4 21816735297
noncomputable def c5559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fc3f20ffb0ff3fc4cf10fc4fcc00c0ccc03c43fd
noncomputable def c5559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5559t⟩
theorem c5559t_closed : every (GhostNGram.checkLocal c5559M c5559S 1) c5559t.values = true := by
  decide +kernel
noncomputable def c5559 : VerifiedNonhalting4 := ⟨c5559M,
  GhostNGram.check_neverHalts c5559M c5559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5559t_closed)⟩
noncomputable def c5560M : Machine 4 := unpackMachine4 21819935297
noncomputable def c5560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfffc3fc3fec0fccff0ff4cf13fc4fcc00c0ccc03c43f2
noncomputable def c5560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5560t⟩
theorem c5560t_closed : every (GhostNGram.checkLocal c5560M c5560S 1) c5560t.values = true := by
  decide +kernel
noncomputable def c5560 : VerifiedNonhalting4 := ⟨c5560M,
  GhostNGram.check_neverHalts c5560M c5560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5560t_closed)⟩
noncomputable def c5561M : Machine 4 := unpackMachine4 21791135457
noncomputable def c5561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c5561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c7c31f3f0ffcfff3f31
noncomputable def c5561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5561tll c5561tlr
noncomputable def c5561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ffdfff7cfdfcf40fd33f43fd
noncomputable def c5561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffff3f33fc33ff338fceff38f3f
noncomputable def c5561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5561trl c5561trr
noncomputable def c5561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c5561tl c5561tr
noncomputable def c5561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5561t⟩
theorem c5561tll_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561tll.values = true := by
  decide +kernel
theorem c5561tlr_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561tlr.values = true := by
  decide +kernel
theorem c5561tl_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5561tll c5561tlr (by decide +kernel) c5561tll_closed c5561tlr_closed
theorem c5561trl_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561trl.values = true := by
  decide +kernel
theorem c5561trr_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561trr.values = true := by
  decide +kernel
theorem c5561tr_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5561trl c5561trr (by decide +kernel) c5561trl_closed c5561trr_closed
theorem c5561t_closed : every (GhostNGram.checkLocal c5561M c5561S 1) c5561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c5561tl c5561tr (by decide +kernel) c5561tl_closed c5561tr_closed
noncomputable def c5561 : VerifiedNonhalting4 := ⟨c5561M,
  GhostNGram.check_neverHalts c5561M c5561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5561t_closed)⟩
noncomputable def c5562M : Machine 4 := unpackMachine4 21823135457
noncomputable def c5562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f7ffcf0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c5562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfe33fc3fffff43f2f3f43fd3ff4cfe
noncomputable def c5562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5562tl c5562tr
noncomputable def c5562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5562t⟩
theorem c5562tl_closed : every (GhostNGram.checkLocal c5562M c5562S 1) c5562tl.values = true := by
  decide +kernel
theorem c5562tr_closed : every (GhostNGram.checkLocal c5562M c5562S 1) c5562tr.values = true := by
  decide +kernel
theorem c5562t_closed : every (GhostNGram.checkLocal c5562M c5562S 1) c5562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5562tl c5562tr (by decide +kernel) c5562tl_closed c5562tr_closed
noncomputable def c5562 : VerifiedNonhalting4 := ⟨c5562M,
  GhostNGram.check_neverHalts c5562M c5562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5562t_closed)⟩
noncomputable def c5563M : Machine 4 := unpackMachine4 21765535477
noncomputable def c5563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff7cf1c3c4cf10ff4cfcf3f00fc00c3030c3f00f1
noncomputable def c5563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffcf38fceff38c0ef038ff20fcb3f2ffc83ce
noncomputable def c5563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5563tl c5563tr
noncomputable def c5563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5563t⟩
theorem c5563tl_closed : every (GhostNGram.checkLocal c5563M c5563S 1) c5563tl.values = true := by
  decide +kernel
theorem c5563tr_closed : every (GhostNGram.checkLocal c5563M c5563S 1) c5563tr.values = true := by
  decide +kernel
theorem c5563t_closed : every (GhostNGram.checkLocal c5563M c5563S 1) c5563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5563tl c5563tr (by decide +kernel) c5563tl_closed c5563tr_closed
noncomputable def c5563 : VerifiedNonhalting4 := ⟨c5563M,
  GhostNGram.check_neverHalts c5563M c5563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5563t_closed)⟩
noncomputable def c5564M : Machine 4 := unpackMachine4 21813535477
noncomputable def c5564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f03fd
noncomputable def c5564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5564t⟩
theorem c5564t_closed : every (GhostNGram.checkLocal c5564M c5564S 1) c5564t.values = true := by
  decide +kernel
noncomputable def c5564 : VerifiedNonhalting4 := ⟨c5564M,
  GhostNGram.check_neverHalts c5564M c5564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5564t_closed)⟩
noncomputable def c5565M : Machine 4 := unpackMachine4 21819935477
noncomputable def c5565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ffbcfe0ffbffef0f83fd0fc8ffc00c0cfc03c4cfe
noncomputable def c5565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5565t⟩
theorem c5565t_closed : every (GhostNGram.checkLocal c5565M c5565S 1) c5565t.values = true := by
  decide +kernel
noncomputable def c5565 : VerifiedNonhalting4 := ⟨c5565M,
  GhostNGram.check_neverHalts c5565M c5565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5565t_closed)⟩
noncomputable def c5566M : Machine 4 := unpackMachine4 21823135477
noncomputable def c5566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f03fd
noncomputable def c5566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5566t⟩
theorem c5566t_closed : every (GhostNGram.checkLocal c5566M c5566S 1) c5566t.values = true := by
  decide +kernel
noncomputable def c5566 : VerifiedNonhalting4 := ⟨c5566M,
  GhostNGram.check_neverHalts c5566M c5566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5566t_closed)⟩
noncomputable def c5567M : Machine 4 := unpackMachine4 21954335497
noncomputable def c5567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3f00f100c3c3c33f30f1
noncomputable def c5567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff3fcbff2c0c83f2cfc8c03
noncomputable def c5567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5567tl c5567tr
noncomputable def c5567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5567t⟩
theorem c5567tl_closed : every (GhostNGram.checkLocal c5567M c5567S 1) c5567tl.values = true := by
  decide +kernel
theorem c5567tr_closed : every (GhostNGram.checkLocal c5567M c5567S 1) c5567tr.values = true := by
  decide +kernel
theorem c5567t_closed : every (GhostNGram.checkLocal c5567M c5567S 1) c5567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5567tl c5567tr (by decide +kernel) c5567tl_closed c5567tr_closed
noncomputable def c5567 : VerifiedNonhalting4 := ⟨c5567M,
  GhostNGram.check_neverHalts c5567M c5567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5567t_closed)⟩
noncomputable def c5568M : Machine 4 := unpackMachine4 22018335497
noncomputable def c5568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3f00f100c3c3c33f30f1
noncomputable def c5568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccffffc80030fcb3f23fcb003
noncomputable def c5568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5568tl c5568tr
noncomputable def c5568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5568t⟩
theorem c5568tl_closed : every (GhostNGram.checkLocal c5568M c5568S 1) c5568tl.values = true := by
  decide +kernel
theorem c5568tr_closed : every (GhostNGram.checkLocal c5568M c5568S 1) c5568tr.values = true := by
  decide +kernel
theorem c5568t_closed : every (GhostNGram.checkLocal c5568M c5568S 1) c5568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5568tl c5568tr (by decide +kernel) c5568tl_closed c5568tr_closed
noncomputable def c5568 : VerifiedNonhalting4 := ⟨c5568M,
  GhostNGram.check_neverHalts c5568M c5568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5568t_closed)⟩
noncomputable def c5569M : Machine 4 := unpackMachine4 22338335497
noncomputable def c5569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff00c3fd0fc8c3f33f40f103f7c3c00c0c3c33f3cfd
noncomputable def c5569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5569t⟩
theorem c5569t_closed : every (GhostNGram.checkLocal c5569M c5569S 1) c5569t.values = true := by
  decide +kernel
noncomputable def c5569 : VerifiedNonhalting4 := ⟨c5569M,
  GhostNGram.check_neverHalts c5569M c5569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5569t_closed)⟩
noncomputable def c5570M : Machine 4 := unpackMachine4 22594335497
noncomputable def c5570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0c83f2f0cccfdf3f4cfc00c3c3c03c43fd
noncomputable def c5570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5570t⟩
theorem c5570t_closed : every (GhostNGram.checkLocal c5570M c5570S 1) c5570t.values = true := by
  decide +kernel
noncomputable def c5570 : VerifiedNonhalting4 := ⟨c5570M,
  GhostNGram.check_neverHalts c5570M c5570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5570t_closed)⟩
noncomputable def c5571M : Machine 4 := unpackMachine4 22978335497
noncomputable def c5571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fc8ffdfff7c33f3f40f133f4cfc00c3c3cf3f03fd
noncomputable def c5571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5571t⟩
theorem c5571t_closed : every (GhostNGram.checkLocal c5571M c5571S 1) c5571t.values = true := by
  decide +kernel
noncomputable def c5571 : VerifiedNonhalting4 := ⟨c5571M,
  GhostNGram.check_neverHalts c5571M c5571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5571t_closed)⟩
noncomputable def c5572M : Machine 4 := unpackMachine4 21835943217
noncomputable def c5572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcbffd00cb3fdf3f43fd3ff7c3d33c7cf103c4030c0c3c31c3c4cfd
noncomputable def c5572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff300ccff3f383cecf3bfce33380cec33800e3fcbff2c03bcce
noncomputable def c5572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5572tl c5572tr
noncomputable def c5572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5572t⟩
theorem c5572tl_closed : every (GhostNGram.checkLocal c5572M c5572S 1) c5572tl.values = true := by
  decide +kernel
theorem c5572tr_closed : every (GhostNGram.checkLocal c5572M c5572S 1) c5572tr.values = true := by
  decide +kernel
theorem c5572t_closed : every (GhostNGram.checkLocal c5572M c5572S 1) c5572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5572tl c5572tr (by decide +kernel) c5572tl_closed c5572tr_closed
noncomputable def c5572 : VerifiedNonhalting4 := ⟨c5572M,
  GhostNGram.check_neverHalts c5572M c5572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5572t_closed)⟩
noncomputable def c5573M : Machine 4 := unpackMachine4 22475943217
noncomputable def c5573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fd03c70f100c3c30f0c7c3d
noncomputable def c5573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcccef338c333fcbff200c83f2cfcb00e
noncomputable def c5573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5573tl c5573tr
noncomputable def c5573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5573t⟩
theorem c5573tl_closed : every (GhostNGram.checkLocal c5573M c5573S 1) c5573tl.values = true := by
  decide +kernel
theorem c5573tr_closed : every (GhostNGram.checkLocal c5573M c5573S 1) c5573tr.values = true := by
  decide +kernel
theorem c5573t_closed : every (GhostNGram.checkLocal c5573M c5573S 1) c5573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5573tl c5573tr (by decide +kernel) c5573tl_closed c5573tr_closed
noncomputable def c5573 : VerifiedNonhalting4 := ⟨c5573M,
  GhostNGram.check_neverHalts c5573M c5573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5573t_closed)⟩
noncomputable def c5574M : Machine 4 := unpackMachine4 21781543277
noncomputable def c5574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f4c3df0f70fd03c7f0cf0c730c00c030c3c330f1
noncomputable def c5574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff33bff23338c3fcfcb0f20fcbffdcff4ffd03c8ff2
noncomputable def c5574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5574tl c5574tr
noncomputable def c5574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5574t⟩
theorem c5574tl_closed : every (GhostNGram.checkLocal c5574M c5574S 1) c5574tl.values = true := by
  decide +kernel
theorem c5574tr_closed : every (GhostNGram.checkLocal c5574M c5574S 1) c5574tr.values = true := by
  decide +kernel
theorem c5574t_closed : every (GhostNGram.checkLocal c5574M c5574S 1) c5574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5574tl c5574tr (by decide +kernel) c5574tl_closed c5574tr_closed
noncomputable def c5574 : VerifiedNonhalting4 := ⟨c5574M,
  GhostNGram.check_neverHalts c5574M c5574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5574t_closed)⟩
noncomputable def c5575M : Machine 4 := unpackMachine4 21781543377
noncomputable def c5575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff13c0f7fcf1003c7f0f1fcfc7fc31fccc43f0c000c0330cfc0c7ff31
noncomputable def c5575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff0f3fcf3ce3c338fcce3ff3803fd00fc830fd3ccf4ff3d0f3f40c0e
noncomputable def c5575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c5575tl c5575tr
noncomputable def c5575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5575t⟩
theorem c5575tl_closed : every (GhostNGram.checkLocal c5575M c5575S 2) c5575tl.values = true := by
  decide +kernel
theorem c5575tr_closed : every (GhostNGram.checkLocal c5575M c5575S 2) c5575tr.values = true := by
  decide +kernel
theorem c5575t_closed : every (GhostNGram.checkLocal c5575M c5575S 2) c5575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c5575tl c5575tr (by decide +kernel) c5575tl_closed c5575tr_closed
noncomputable def c5575 : VerifiedNonhalting4 := ⟨c5575M,
  GhostNGram.check_neverHalts c5575M c5575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5575t_closed)⟩
noncomputable def c5576M : Machine 4 := unpackMachine4 21781543397
noncomputable def c5576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff13c0f7fcf1003c7f0f1fcfc7fc31fccc43f0c000c0330cfc0c7ff31
noncomputable def c5576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff0f3fcffce3f338f3ce030fc03fd00fc830fd3ccf4ff3d0f3f4f0ce
noncomputable def c5576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c5576tl c5576tr
noncomputable def c5576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5576t⟩
theorem c5576tl_closed : every (GhostNGram.checkLocal c5576M c5576S 2) c5576tl.values = true := by
  decide +kernel
theorem c5576tr_closed : every (GhostNGram.checkLocal c5576M c5576S 2) c5576tr.values = true := by
  decide +kernel
theorem c5576t_closed : every (GhostNGram.checkLocal c5576M c5576S 2) c5576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c5576tl c5576tr (by decide +kernel) c5576tl_closed c5576tr_closed
noncomputable def c5576 : VerifiedNonhalting4 := ⟨c5576M,
  GhostNGram.check_neverHalts c5576M c5576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5576t_closed)⟩
noncomputable def c5577M : Machine 4 := unpackMachine4 21781543477
noncomputable def c5577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f7f3c00c033c3cf3c31
noncomputable def c5577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffccef0fc3f20ff4cf2f3c8cce
noncomputable def c5577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5577tl c5577tr
noncomputable def c5577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5577t⟩
theorem c5577tl_closed : every (GhostNGram.checkLocal c5577M c5577S 1) c5577tl.values = true := by
  decide +kernel
theorem c5577tr_closed : every (GhostNGram.checkLocal c5577M c5577S 1) c5577tr.values = true := by
  decide +kernel
theorem c5577t_closed : every (GhostNGram.checkLocal c5577M c5577S 1) c5577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5577tl c5577tr (by decide +kernel) c5577tl_closed c5577tr_closed
noncomputable def c5577 : VerifiedNonhalting4 := ⟨c5577M,
  GhostNGram.check_neverHalts c5577M c5577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5577t_closed)⟩
noncomputable def c5578M : Machine 4 := unpackMachine4 21781543597
noncomputable def c5578tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c403f1fc0c400f1fc3c43f3c3fcf0f33c000c0333cfccf3ff3c
noncomputable def c5578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd0f3f7ff3d0c3f4f0fd3ccf7f33dfffc4f03dfc0f4ff3d
noncomputable def c5578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c5578tll c5578tlr
noncomputable def c5578trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc8f0ce3fff7fffd00fcbf3fd03ff433fdff3f403fd3cff43ffd
noncomputable def c5578trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3cff3f3fffcfffff3830ff3cf3bf3ce3ff380cff
noncomputable def c5578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c5578trl c5578trr
noncomputable def c5578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c5578tl c5578tr
noncomputable def c5578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c5578t⟩
theorem c5578tll_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578tll.values = true := by
  decide +kernel
theorem c5578tlr_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578tlr.values = true := by
  decide +kernel
theorem c5578tl_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c5578tll c5578tlr (by decide +kernel) c5578tll_closed c5578tlr_closed
theorem c5578trl_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578trl.values = true := by
  decide +kernel
theorem c5578trr_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578trr.values = true := by
  decide +kernel
theorem c5578tr_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c5578trl c5578trr (by decide +kernel) c5578trl_closed c5578trr_closed
theorem c5578t_closed : every (GhostNGram.checkLocal c5578M c5578S 2) c5578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c5578tl c5578tr (by decide +kernel) c5578tl_closed c5578tr_closed
noncomputable def c5578 : VerifiedNonhalting4 := ⟨c5578M,
  GhostNGram.check_neverHalts c5578M c5578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5578t_closed)⟩
noncomputable def c5579M : Machine 4 := unpackMachine4 22491943217
noncomputable def c5579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff7cfd0ff7f3dffc7c3d33f40f1f0c7f31f3c0030f0c3f30ffc3cf1
noncomputable def c5579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3333fffcef338fce30cff0e0c38f0e30380320fc800ef038cce
noncomputable def c5579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5579tl c5579tr
noncomputable def c5579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5579t⟩
theorem c5579tl_closed : every (GhostNGram.checkLocal c5579M c5579S 1) c5579tl.values = true := by
  decide +kernel
theorem c5579tr_closed : every (GhostNGram.checkLocal c5579M c5579S 1) c5579tr.values = true := by
  decide +kernel
theorem c5579t_closed : every (GhostNGram.checkLocal c5579M c5579S 1) c5579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5579tl c5579tr (by decide +kernel) c5579tl_closed c5579tr_closed
noncomputable def c5579 : VerifiedNonhalting4 := ⟨c5579M,
  GhostNGram.check_neverHalts c5579M c5579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5579t_closed)⟩
noncomputable def c5580M : Machine 4 := unpackMachine4 21791143217
noncomputable def c5580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7f3df0f4f3d03f7cf1ffc7f3100c3c3103c4c3d
noncomputable def c5580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cfcf3ffcffcce3f383f23ff7ffd333bfce
noncomputable def c5580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5580tl c5580tr
noncomputable def c5580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5580t⟩
theorem c5580tl_closed : every (GhostNGram.checkLocal c5580M c5580S 1) c5580tl.values = true := by
  decide +kernel
theorem c5580tr_closed : every (GhostNGram.checkLocal c5580M c5580S 1) c5580tr.values = true := by
  decide +kernel
theorem c5580t_closed : every (GhostNGram.checkLocal c5580M c5580S 1) c5580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5580tl c5580tr (by decide +kernel) c5580tl_closed c5580tr_closed
noncomputable def c5580 : VerifiedNonhalting4 := ⟨c5580M,
  GhostNGram.check_neverHalts c5580M c5580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5580t_closed)⟩
noncomputable def c5581M : Machine 4 := unpackMachine4 21867943217
noncomputable def c5581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c5581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3ffbffef00fcfe0fcbc3e33f83fe
noncomputable def c5581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5581tl c5581tr
noncomputable def c5581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5581t⟩
theorem c5581tl_closed : every (GhostNGram.checkLocal c5581M c5581S 1) c5581tl.values = true := by
  decide +kernel
theorem c5581tr_closed : every (GhostNGram.checkLocal c5581M c5581S 1) c5581tr.values = true := by
  decide +kernel
theorem c5581t_closed : every (GhostNGram.checkLocal c5581M c5581S 1) c5581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5581tl c5581tr (by decide +kernel) c5581tl_closed c5581tr_closed
noncomputable def c5581 : VerifiedNonhalting4 := ⟨c5581M,
  GhostNGram.check_neverHalts c5581M c5581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5581t_closed)⟩
noncomputable def c5582M : Machine 4 := unpackMachine4 22507943217
noncomputable def c5582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff3fbc33f0fbc320fc8cfef3f7c3d33f7c3100c3c3003c43fd
noncomputable def c5582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5582t⟩
theorem c5582t_closed : every (GhostNGram.checkLocal c5582M c5582S 1) c5582t.values = true := by
  decide +kernel
noncomputable def c5582 : VerifiedNonhalting4 := ⟨c5582M,
  GhostNGram.check_neverHalts c5582M c5582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5582t_closed)⟩
noncomputable def c5583M : Machine 4 := unpackMachine4 21813543397
noncomputable def c5583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d033c7f3f1fffc7f031000c033cc0ff3000f1
noncomputable def c5583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3fff80f3f0c3fc03f20c3f43cfd00ff4f0fe
noncomputable def c5583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c5583tl c5583tr
noncomputable def c5583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c5583t⟩
theorem c5583tl_closed : every (GhostNGram.checkLocal c5583M c5583S 2) c5583tl.values = true := by
  decide +kernel
theorem c5583tr_closed : every (GhostNGram.checkLocal c5583M c5583S 2) c5583tr.values = true := by
  decide +kernel
theorem c5583t_closed : every (GhostNGram.checkLocal c5583M c5583S 2) c5583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c5583tl c5583tr (by decide +kernel) c5583tl_closed c5583tr_closed
noncomputable def c5583 : VerifiedNonhalting4 := ⟨c5583M,
  GhostNGram.check_neverHalts c5583M c5583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5583t_closed)⟩
noncomputable def c5584M : Machine 4 := unpackMachine4 21813543597
noncomputable def c5584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fd00ff433fd3c3f7f03d0c3f7f0fd03fc7f031003c4f3fc000c033fcfcff0f03d
noncomputable def c5584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffc30ff0cffc3fff3c3f803f203fc8fffd03ff43ffdffff7f0fe
noncomputable def c5584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c5584tl c5584tr
noncomputable def c5584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5584t⟩
theorem c5584tl_closed : every (GhostNGram.checkLocal c5584M c5584S 2) c5584tl.values = true := by
  decide +kernel
theorem c5584tr_closed : every (GhostNGram.checkLocal c5584M c5584S 2) c5584tr.values = true := by
  decide +kernel
theorem c5584t_closed : every (GhostNGram.checkLocal c5584M c5584S 2) c5584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c5584tl c5584tr (by decide +kernel) c5584tl_closed c5584tr_closed
noncomputable def c5584 : VerifiedNonhalting4 := ⟨c5584M,
  GhostNGram.check_neverHalts c5584M c5584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5584t_closed)⟩
noncomputable def c5585M : Machine 4 := unpackMachine4 21823143217
noncomputable def c5585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f43f100c3c3103c7c3d
noncomputable def c5585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfefff43f233f8cff
noncomputable def c5585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5585tl c5585tr
noncomputable def c5585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5585t⟩
theorem c5585tl_closed : every (GhostNGram.checkLocal c5585M c5585S 1) c5585tl.values = true := by
  decide +kernel
theorem c5585tr_closed : every (GhostNGram.checkLocal c5585M c5585S 1) c5585tr.values = true := by
  decide +kernel
theorem c5585t_closed : every (GhostNGram.checkLocal c5585M c5585S 1) c5585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5585tl c5585tr (by decide +kernel) c5585tl_closed c5585tr_closed
noncomputable def c5585 : VerifiedNonhalting4 := ⟨c5585M,
  GhostNGram.check_neverHalts c5585M c5585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5585t_closed)⟩
noncomputable def c5586M : Machine 4 := unpackMachine4 21765551457
noncomputable def c5586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30c40f100c003cc0f30f1
noncomputable def c5586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff333bcce33fc0cecfc8ff2ffcb0ce
noncomputable def c5586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5586tl c5586tr
noncomputable def c5586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5586t⟩
theorem c5586tl_closed : every (GhostNGram.checkLocal c5586M c5586S 1) c5586tl.values = true := by
  decide +kernel
theorem c5586tr_closed : every (GhostNGram.checkLocal c5586M c5586S 1) c5586tr.values = true := by
  decide +kernel
theorem c5586t_closed : every (GhostNGram.checkLocal c5586M c5586S 1) c5586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5586tl c5586tr (by decide +kernel) c5586tl_closed c5586tr_closed
noncomputable def c5586 : VerifiedNonhalting4 := ⟨c5586M,
  GhostNGram.check_neverHalts c5586M c5586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5586t_closed)⟩
noncomputable def c5587M : Machine 4 := unpackMachine4 21832751217
noncomputable def c5587tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4cf1f3c40f100c3030c0c70f1
noncomputable def c5587tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c5587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c5587tll c5587tlr
noncomputable def c5587trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c0ef038ff2f3c83f2cfcbff2
noncomputable def c5587trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fffce0f3b3ce3f3bc03
noncomputable def c5587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c5587trl c5587trr
noncomputable def c5587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5587tl c5587tr
noncomputable def c5587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5587t⟩
theorem c5587tll_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587tll.values = true := by
  decide +kernel
theorem c5587tlr_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587tlr.values = true := by
  decide +kernel
theorem c5587tl_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c5587tll c5587tlr (by decide +kernel) c5587tll_closed c5587tlr_closed
theorem c5587trl_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587trl.values = true := by
  decide +kernel
theorem c5587trr_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587trr.values = true := by
  decide +kernel
theorem c5587tr_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c5587trl c5587trr (by decide +kernel) c5587trl_closed c5587trr_closed
theorem c5587t_closed : every (GhostNGram.checkLocal c5587M c5587S 1) c5587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5587tl c5587tr (by decide +kernel) c5587tl_closed c5587tr_closed
noncomputable def c5587 : VerifiedNonhalting4 := ⟨c5587M,
  GhostNGram.check_neverHalts c5587M c5587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5587t_closed)⟩
noncomputable def c5588M : Machine 4 := unpackMachine4 22472751217
noncomputable def c5588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd30cb3fdf3f43fd3ff70f1c0f703100c3c3003c4cfd
noncomputable def c5588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff33bc33f0ffff2f03b3f2f3c83f23fc8cce
noncomputable def c5588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5588tl c5588tr
noncomputable def c5588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5588t⟩
theorem c5588tl_closed : every (GhostNGram.checkLocal c5588M c5588S 1) c5588tl.values = true := by
  decide +kernel
theorem c5588tr_closed : every (GhostNGram.checkLocal c5588M c5588S 1) c5588tr.values = true := by
  decide +kernel
theorem c5588t_closed : every (GhostNGram.checkLocal c5588M c5588S 1) c5588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5588tl c5588tr (by decide +kernel) c5588tl_closed c5588tr_closed
noncomputable def c5588 : VerifiedNonhalting4 := ⟨c5588M,
  GhostNGram.check_neverHalts c5588M c5588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5588t_closed)⟩
noncomputable def c5589M : Machine 4 := unpackMachine4 21835951217
noncomputable def c5589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff200c8ffdfff43f20ff4cf1f3c40f100c3030c3c73fd
noncomputable def c5589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fffcecf38fce300cccef3380ce003b00ec3383ce
noncomputable def c5589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5589tl c5589tr
noncomputable def c5589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5589t⟩
theorem c5589tl_closed : every (GhostNGram.checkLocal c5589M c5589S 1) c5589tl.values = true := by
  decide +kernel
theorem c5589tr_closed : every (GhostNGram.checkLocal c5589M c5589S 1) c5589tr.values = true := by
  decide +kernel
theorem c5589t_closed : every (GhostNGram.checkLocal c5589M c5589S 1) c5589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5589tl c5589tr (by decide +kernel) c5589tl_closed c5589tr_closed
noncomputable def c5589 : VerifiedNonhalting4 := ⟨c5589M,
  GhostNGram.check_neverHalts c5589M c5589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5589t_closed)⟩
noncomputable def c5590M : Machine 4 := unpackMachine4 22475951217
noncomputable def c5590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd00c83fdcff4ffdc3c4cfd00c3c3003c7cfd
noncomputable def c5590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcccef338c33ffcb00e0fcb3f23fcbc0e
noncomputable def c5590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5590tl c5590tr
noncomputable def c5590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5590t⟩
theorem c5590tl_closed : every (GhostNGram.checkLocal c5590M c5590S 1) c5590tl.values = true := by
  decide +kernel
theorem c5590tr_closed : every (GhostNGram.checkLocal c5590M c5590S 1) c5590tr.values = true := by
  decide +kernel
theorem c5590t_closed : every (GhostNGram.checkLocal c5590M c5590S 1) c5590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5590tl c5590tr (by decide +kernel) c5590tl_closed c5590tr_closed
noncomputable def c5590 : VerifiedNonhalting4 := ⟨c5590M,
  GhostNGram.check_neverHalts c5590M c5590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5590t_closed)⟩
noncomputable def c5591M : Machine 4 := unpackMachine4 21775151217
noncomputable def c5591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33383fd0fc83f100c00f133c4ff1
noncomputable def c5591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff3f3b03f03fccff
noncomputable def c5591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5591tl c5591tr
noncomputable def c5591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5591t⟩
theorem c5591tl_closed : every (GhostNGram.checkLocal c5591M c5591S 1) c5591tl.values = true := by
  decide +kernel
theorem c5591tr_closed : every (GhostNGram.checkLocal c5591M c5591S 1) c5591tr.values = true := by
  decide +kernel
theorem c5591t_closed : every (GhostNGram.checkLocal c5591M c5591S 1) c5591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5591tl c5591tr (by decide +kernel) c5591tl_closed c5591tr_closed
noncomputable def c5591 : VerifiedNonhalting4 := ⟨c5591M,
  GhostNGram.check_neverHalts c5591M c5591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5591t_closed)⟩
noncomputable def c5592M : Machine 4 := unpackMachine4 21848751217
noncomputable def c5592tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333d3ccf4f03dfc0f4033d3c3c7f0f1000c3c030003c4303d
noncomputable def c5592tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff7f0fd00ff433fdffcf430fd03cf43f3d3fcf4f0fd
noncomputable def c5592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c5592tll c5592tlr
noncomputable def c5592trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00e0c338f3f2fcfc8f00efc3c803f2fc0c830f23c3c833f2
noncomputable def c5592trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03f0c3fcf0fffcf3bf003fc33833ce3cf38f03f
noncomputable def c5592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c5592trl c5592trr
noncomputable def c5592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c5592tl c5592tr
noncomputable def c5592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5592t⟩
theorem c5592tll_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592tll.values = true := by
  decide +kernel
theorem c5592tlr_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592tlr.values = true := by
  decide +kernel
theorem c5592tl_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c5592tll c5592tlr (by decide +kernel) c5592tll_closed c5592tlr_closed
theorem c5592trl_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592trl.values = true := by
  decide +kernel
theorem c5592trr_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592trr.values = true := by
  decide +kernel
theorem c5592tr_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c5592trl c5592trr (by decide +kernel) c5592trl_closed c5592trr_closed
theorem c5592t_closed : every (GhostNGram.checkLocal c5592M c5592S 2) c5592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c5592tl c5592tr (by decide +kernel) c5592tl_closed c5592tr_closed
noncomputable def c5592 : VerifiedNonhalting4 := ⟨c5592M,
  GhostNGram.check_neverHalts c5592M c5592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5592t_closed)⟩
noncomputable def c5593M : Machine 4 := unpackMachine4 22488751217
noncomputable def c5593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f433d33f4c3d00c3c3003c7c3d
noncomputable def c5593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc33f0ffc0ef0c8cf20fc8cce
noncomputable def c5593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5593tl c5593tr
noncomputable def c5593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5593t⟩
theorem c5593tl_closed : every (GhostNGram.checkLocal c5593M c5593S 1) c5593tl.values = true := by
  decide +kernel
theorem c5593tr_closed : every (GhostNGram.checkLocal c5593M c5593S 1) c5593tr.values = true := by
  decide +kernel
theorem c5593t_closed : every (GhostNGram.checkLocal c5593M c5593S 1) c5593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5593tl c5593tr (by decide +kernel) c5593tl_closed c5593tr_closed
noncomputable def c5593 : VerifiedNonhalting4 := ⟨c5593M,
  GhostNGram.check_neverHalts c5593M c5593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5593t_closed)⟩
noncomputable def c5594M : Machine 4 := unpackMachine4 22491951217
noncomputable def c5594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83fd3ff4032f3c00f100c3c30fcc0cfd
noncomputable def c5594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcce30ccf333c3bf0e303bc0e0c38cce
noncomputable def c5594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5594tl c5594tr
noncomputable def c5594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5594t⟩
theorem c5594tl_closed : every (GhostNGram.checkLocal c5594M c5594S 1) c5594tl.values = true := by
  decide +kernel
theorem c5594tr_closed : every (GhostNGram.checkLocal c5594M c5594S 1) c5594tr.values = true := by
  decide +kernel
theorem c5594t_closed : every (GhostNGram.checkLocal c5594M c5594S 1) c5594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5594tl c5594tr (by decide +kernel) c5594tl_closed c5594tr_closed
noncomputable def c5594 : VerifiedNonhalting4 := ⟨c5594M,
  GhostNGram.check_neverHalts c5594M c5594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5594t_closed)⟩
noncomputable def c5595M : Machine 4 := unpackMachine4 21797551257
noncomputable def c5595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff33fbc3f0fc8cf2f3cbc3ef3f40f133f7c0c00c3c30c0c43fd
noncomputable def c5595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5595t⟩
theorem c5595t_closed : every (GhostNGram.checkLocal c5595M c5595S 1) c5595t.values = true := by
  decide +kernel
noncomputable def c5595 : VerifiedNonhalting4 := ⟨c5595M,
  GhostNGram.check_neverHalts c5595M c5595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5595t_closed)⟩
noncomputable def c5596M : Machine 4 := unpackMachine4 21797551457
noncomputable def c5596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cfef3f80f100c3c3cf0c43fd
noncomputable def c5596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5596t⟩
theorem c5596t_closed : every (GhostNGram.checkLocal c5596M c5596S 1) c5596t.values = true := by
  decide +kernel
noncomputable def c5596 : VerifiedNonhalting4 := ⟨c5596M,
  GhostNGram.check_neverHalts c5596M c5596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5596t_closed)⟩
noncomputable def c5597M : Machine 4 := unpackMachine4 21864751217
noncomputable def c5597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c5597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3ffbffef00fcfe0fcbc3e33f83fe
noncomputable def c5597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5597tl c5597tr
noncomputable def c5597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5597t⟩
theorem c5597tl_closed : every (GhostNGram.checkLocal c5597M c5597S 1) c5597tl.values = true := by
  decide +kernel
theorem c5597tr_closed : every (GhostNGram.checkLocal c5597M c5597S 1) c5597tr.values = true := by
  decide +kernel
theorem c5597t_closed : every (GhostNGram.checkLocal c5597M c5597S 1) c5597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5597tl c5597tr (by decide +kernel) c5597tl_closed c5597tr_closed
noncomputable def c5597 : VerifiedNonhalting4 := ⟨c5597M,
  GhostNGram.check_neverHalts c5597M c5597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5597t_closed)⟩
noncomputable def c5598M : Machine 4 := unpackMachine4 22504751217
noncomputable def c5598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff3fbc33f0fbc320fc8cfef3f7c3d33f7c3100c3c3003c43fd
noncomputable def c5598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5598t⟩
theorem c5598t_closed : every (GhostNGram.checkLocal c5598M c5598S 1) c5598t.values = true := by
  decide +kernel
noncomputable def c5598 : VerifiedNonhalting4 := ⟨c5598M,
  GhostNGram.check_neverHalts c5598M c5598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5598t_closed)⟩
noncomputable def c5599M : Machine 4 := unpackMachine4 21867951217
noncomputable def c5599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef00c3fe33fbcfe3ff83f20ff7c3233c4030c0c00f1f3c7c3e
noncomputable def c5599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5599t⟩
theorem c5599t_closed : every (GhostNGram.checkLocal c5599M c5599S 1) c5599t.values = true := by
  decide +kernel
noncomputable def c5599 : VerifiedNonhalting4 := ⟨c5599M,
  GhostNGram.check_neverHalts c5599M c5599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5599t_closed)⟩
noncomputable def c5600M : Machine 4 := unpackMachine4 22507951217
noncomputable def c5600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccff0fcbc3e33fbcfd0ff40f100c3c3033f7c32
noncomputable def c5600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5600t⟩
theorem c5600t_closed : every (GhostNGram.checkLocal c5600M c5600S 1) c5600t.values = true := by
  decide +kernel
noncomputable def c5600 : VerifiedNonhalting4 := ⟨c5600M,
  GhostNGram.check_neverHalts c5600M c5600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5600t_closed)⟩
noncomputable def c5601M : Machine 4 := unpackMachine4 21871151217
noncomputable def c5601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd33c7cf100c303003c4cfd
noncomputable def c5601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff0ff8ffef0f8cfef3fbffe
noncomputable def c5601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5601tl c5601tr
noncomputable def c5601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5601t⟩
theorem c5601tl_closed : every (GhostNGram.checkLocal c5601M c5601S 1) c5601tl.values = true := by
  decide +kernel
theorem c5601tr_closed : every (GhostNGram.checkLocal c5601M c5601S 1) c5601tr.values = true := by
  decide +kernel
theorem c5601t_closed : every (GhostNGram.checkLocal c5601M c5601S 1) c5601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5601tl c5601tr (by decide +kernel) c5601tl_closed c5601tr_closed
noncomputable def c5601 : VerifiedNonhalting4 := ⟨c5601M,
  GhostNGram.check_neverHalts c5601M c5601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5601t_closed)⟩
noncomputable def c5602M : Machine 4 := unpackMachine4 22511151217
noncomputable def c5602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0f8cfef0cfcfd0ff40f100c3c3033f43f2
noncomputable def c5602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5602t⟩
theorem c5602t_closed : every (GhostNGram.checkLocal c5602M c5602S 1) c5602t.values = true := by
  decide +kernel
noncomputable def c5602 : VerifiedNonhalting4 := ⟨c5602M,
  GhostNGram.check_neverHalts c5602M c5602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5602t_closed)⟩
noncomputable def c5603M : Machine 4 := unpackMachine4 21826399437
noncomputable def c5603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c5603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3c333fc3ff3ff7ffd33f7cfd0ff43f2
noncomputable def c5603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5603tl c5603tr
noncomputable def c5603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5603t⟩
theorem c5603tl_closed : every (GhostNGram.checkLocal c5603M c5603S 1) c5603tl.values = true := by
  decide +kernel
theorem c5603tr_closed : every (GhostNGram.checkLocal c5603M c5603S 1) c5603tr.values = true := by
  decide +kernel
theorem c5603t_closed : every (GhostNGram.checkLocal c5603M c5603S 1) c5603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5603tl c5603tr (by decide +kernel) c5603tl_closed c5603tr_closed
noncomputable def c5603 : VerifiedNonhalting4 := ⟨c5603M,
  GhostNGram.check_neverHalts c5603M c5603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5603t_closed)⟩
noncomputable def c5604M : Machine 4 := unpackMachine4 21826399457
noncomputable def c5604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f0cffd0fc80ff33f43f130f43fc00c00fc03c43fd
noncomputable def c5604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5604t⟩
theorem c5604t_closed : every (GhostNGram.checkLocal c5604M c5604S 1) c5604t.values = true := by
  decide +kernel
noncomputable def c5604 : VerifiedNonhalting4 := ⟨c5604M,
  GhostNGram.check_neverHalts c5604M c5604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5604t_closed)⟩
noncomputable def c5605M : Machine 4 := unpackMachine4 21826399497
noncomputable def c5605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f20f0cc3f03c40fd00c00fc0ff03fd
noncomputable def c5605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5605t⟩
theorem c5605t_closed : every (GhostNGram.checkLocal c5605M c5605S 1) c5605t.values = true := by
  decide +kernel
noncomputable def c5605 : VerifiedNonhalting4 := ⟨c5605M,
  GhostNGram.check_neverHalts c5605M c5605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5605t_closed)⟩
noncomputable def c5606M : Machine 4 := unpackMachine4 22466399237
noncomputable def c5606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff7c3fd00ff400f1c03c703fd3cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c5606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcfff30ffcf3ff3fffcf0ff333fcfc3f2c0fc8c3f203fcfcff3
noncomputable def c5606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c5606tl c5606tr
noncomputable def c5606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5606t⟩
theorem c5606tl_closed : every (GhostNGram.checkLocal c5606M c5606S 2) c5606tl.values = true := by
  decide +kernel
theorem c5606tr_closed : every (GhostNGram.checkLocal c5606M c5606S 2) c5606tr.values = true := by
  decide +kernel
theorem c5606t_closed : every (GhostNGram.checkLocal c5606M c5606S 2) c5606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c5606tl c5606tr (by decide +kernel) c5606tl_closed c5606tr_closed
noncomputable def c5606 : VerifiedNonhalting4 := ⟨c5606M,
  GhostNGram.check_neverHalts c5606M c5606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5606t_closed)⟩
noncomputable def c5607M : Machine 4 := unpackMachine4 22466399257
noncomputable def c5607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f43f1c0f4cfdc0c4fccff30ccc00c3c0cf3300f1
noncomputable def c5607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffff3f0fc3ff0fcccf3f3cfcf2fff4cf20fc8ff3
noncomputable def c5607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5607tl c5607tr
noncomputable def c5607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5607t⟩
theorem c5607tl_closed : every (GhostNGram.checkLocal c5607M c5607S 1) c5607tl.values = true := by
  decide +kernel
theorem c5607tr_closed : every (GhostNGram.checkLocal c5607M c5607S 1) c5607tr.values = true := by
  decide +kernel
theorem c5607t_closed : every (GhostNGram.checkLocal c5607M c5607S 1) c5607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5607tl c5607tr (by decide +kernel) c5607tl_closed c5607tr_closed
noncomputable def c5607 : VerifiedNonhalting4 := ⟨c5607M,
  GhostNGram.check_neverHalts c5607M c5607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5607t_closed)⟩
noncomputable def c5608M : Machine 4 := unpackMachine4 22466399437
noncomputable def c5608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c5608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffc3f20ff4ffdfff43f3
noncomputable def c5608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5608tl c5608tr
noncomputable def c5608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5608t⟩
theorem c5608tl_closed : every (GhostNGram.checkLocal c5608M c5608S 1) c5608tl.values = true := by
  decide +kernel
theorem c5608tr_closed : every (GhostNGram.checkLocal c5608M c5608S 1) c5608tr.values = true := by
  decide +kernel
theorem c5608t_closed : every (GhostNGram.checkLocal c5608M c5608S 1) c5608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5608tl c5608tr (by decide +kernel) c5608tl_closed c5608tr_closed
noncomputable def c5608 : VerifiedNonhalting4 := ⟨c5608M,
  GhostNGram.check_neverHalts c5608M c5608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5608t_closed)⟩
noncomputable def c5609M : Machine 4 := unpackMachine4 22466399457
noncomputable def c5609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43f20fcfc3df3f4ffc00c0cfc03c43fd
noncomputable def c5609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5609t⟩
theorem c5609t_closed : every (GhostNGram.checkLocal c5609M c5609S 1) c5609t.values = true := by
  decide +kernel
noncomputable def c5609 : VerifiedNonhalting4 := ⟨c5609M,
  GhostNGram.check_neverHalts c5609M c5609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5609t_closed)⟩
noncomputable def c5610M : Machine 4 := unpackMachine4 22466399497
noncomputable def c5610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffd33f43fd03c403033f0ffc0fc43f2
noncomputable def c5610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5610t⟩
theorem c5610t_closed : every (GhostNGram.checkLocal c5610M c5610S 1) c5610t.values = true := by
  decide +kernel
noncomputable def c5610 : VerifiedNonhalting4 := ⟨c5610M,
  GhostNGram.check_neverHalts c5610M c5610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5610t_closed)⟩
noncomputable def c5611M : Machine 4 := unpackMachine4 23045447277
noncomputable def c5611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff00383ce03c403003303f2
noncomputable def c5611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5611t⟩
theorem c5611t_closed : every (GhostNGram.checkLocal c5611M c5611S 1) c5611t.values = true := by
  decide +kernel
noncomputable def c5611 : VerifiedNonhalting4 := ⟨c5611M,
  GhostNGram.check_neverHalts c5611M c5611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5611t_closed)⟩
noncomputable def c5612M : Machine 4 := unpackMachine4 23173447297
noncomputable def c5612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc00303383ce00fc0f103c80cc00c000c00c43f2
noncomputable def c5612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5612t⟩
theorem c5612t_closed : every (GhostNGram.checkLocal c5612M c5612S 1) c5612t.values = true := by
  decide +kernel
noncomputable def c5612 : VerifiedNonhalting4 := ⟨c5612M,
  GhostNGram.check_neverHalts c5612M c5612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5612t_closed)⟩
noncomputable def c5613M : Machine 4 := unpackMachine4 23813447297
noncomputable def c5613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc03303383ce00fc0f103c80cc00c000c30c43f2
noncomputable def c5613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5613t⟩
theorem c5613t_closed : every (GhostNGram.checkLocal c5613M c5613S 1) c5613t.values = true := by
  decide +kernel
noncomputable def c5613 : VerifiedNonhalting4 := ⟨c5613M,
  GhostNGram.check_neverHalts c5613M c5613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5613t_closed)⟩
noncomputable def c5614M : Machine 4 := unpackMachine4 23749447377
noncomputable def c5614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccff0fc8c0e0f380f133c7c0c00c30300330332
noncomputable def c5614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5614t⟩
theorem c5614t_closed : every (GhostNGram.checkLocal c5614M c5614S 1) c5614t.values = true := by
  decide +kernel
noncomputable def c5614 : VerifiedNonhalting4 := ⟨c5614M,
  GhostNGram.check_neverHalts c5614M c5614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5614t_closed)⟩
noncomputable def c5615M : Machine 4 := unpackMachine4 23045511437
noncomputable def c5615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0f00fcc3c03f000c3c3003c33f0
noncomputable def c5615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ffcf3f03fccff3ffc
noncomputable def c5615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5615tll c5615tlr
noncomputable def c5615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e3fcbff20c383f2ffc4ccdf3373f2
noncomputable def c5615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcfcefc383cecf3bfce
noncomputable def c5615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c5615trl c5615trr
noncomputable def c5615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c5615tl c5615tr
noncomputable def c5615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5615t⟩
theorem c5615tll_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615tll.values = true := by
  decide +kernel
theorem c5615tlr_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615tlr.values = true := by
  decide +kernel
theorem c5615tl_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5615tll c5615tlr (by decide +kernel) c5615tll_closed c5615tlr_closed
theorem c5615trl_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615trl.values = true := by
  decide +kernel
theorem c5615trr_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615trr.values = true := by
  decide +kernel
theorem c5615tr_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c5615trl c5615trr (by decide +kernel) c5615trl_closed c5615trr_closed
theorem c5615t_closed : every (GhostNGram.checkLocal c5615M c5615S 1) c5615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c5615tl c5615tr (by decide +kernel) c5615tl_closed c5615tr_closed
noncomputable def c5615 : VerifiedNonhalting4 := ⟨c5615M,
  GhostNGram.check_neverHalts c5615M c5615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5615t_closed)⟩
noncomputable def c5616M : Machine 4 := unpackMachine4 23045599437
noncomputable def c5616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03c70f13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c5616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff3f383cecf38ff20fcb3f2ffcbfce
noncomputable def c5616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5616tl c5616tr
noncomputable def c5616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5616t⟩
theorem c5616tl_closed : every (GhostNGram.checkLocal c5616M c5616S 1) c5616tl.values = true := by
  decide +kernel
theorem c5616tr_closed : every (GhostNGram.checkLocal c5616M c5616S 1) c5616tr.values = true := by
  decide +kernel
theorem c5616t_closed : every (GhostNGram.checkLocal c5616M c5616S 1) c5616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5616tl c5616tr (by decide +kernel) c5616tl_closed c5616tr_closed
noncomputable def c5616 : VerifiedNonhalting4 := ⟨c5616M,
  GhostNGram.check_neverHalts c5616M c5616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5616t_closed)⟩
noncomputable def c5617M : Machine 4 := unpackMachine4 23045447477
noncomputable def c5617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c0e0f380f100c303003f0cf1
noncomputable def c5617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5617t⟩
theorem c5617t_closed : every (GhostNGram.checkLocal c5617M c5617S 1) c5617t.values = true := by
  decide +kernel
noncomputable def c5617 : VerifiedNonhalting4 := ⟨c5617M,
  GhostNGram.check_neverHalts c5617M c5617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5617t_closed)⟩
noncomputable def c5618M : Machine 4 := unpackMachine4 23173447497
noncomputable def c5618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80f1c3c4cf203f30fc00c003cc0f3031
noncomputable def c5618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc0330ffc3f0f3b3ce033b0ce3338fce
noncomputable def c5618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5618tl c5618tr
noncomputable def c5618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5618t⟩
theorem c5618tl_closed : every (GhostNGram.checkLocal c5618M c5618S 1) c5618tl.values = true := by
  decide +kernel
theorem c5618tr_closed : every (GhostNGram.checkLocal c5618M c5618S 1) c5618tr.values = true := by
  decide +kernel
theorem c5618t_closed : every (GhostNGram.checkLocal c5618M c5618S 1) c5618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5618tl c5618tr (by decide +kernel) c5618tl_closed c5618tr_closed
noncomputable def c5618 : VerifiedNonhalting4 := ⟨c5618M,
  GhostNGram.check_neverHalts c5618M c5618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5618t_closed)⟩
noncomputable def c5619M : Machine 4 := unpackMachine4 23813447497
noncomputable def c5619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f1c3c43f203f30fc00c003cc0f3c31
noncomputable def c5619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3330fccff0f3b3ce033b0ce3338fce
noncomputable def c5619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5619tl c5619tr
noncomputable def c5619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5619t⟩
theorem c5619tl_closed : every (GhostNGram.checkLocal c5619M c5619S 1) c5619tl.values = true := by
  decide +kernel
theorem c5619tr_closed : every (GhostNGram.checkLocal c5619M c5619S 1) c5619tr.values = true := by
  decide +kernel
theorem c5619t_closed : every (GhostNGram.checkLocal c5619M c5619S 1) c5619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5619tl c5619tr (by decide +kernel) c5619tl_closed c5619tr_closed
noncomputable def c5619 : VerifiedNonhalting4 := ⟨c5619M,
  GhostNGram.check_neverHalts c5619M c5619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5619t_closed)⟩
noncomputable def c5620M : Machine 4 := unpackMachine4 23112671217
noncomputable def c5620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc0330fc0ce0fc800e0f3803200340cd03c4030c0c003133c40f2
noncomputable def c5620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5620t⟩
theorem c5620t_closed : every (GhostNGram.checkLocal c5620M c5620S 1) c5620t.values = true := by
  decide +kernel
noncomputable def c5620 : VerifiedNonhalting4 := ⟨c5620M,
  GhostNGram.check_neverHalts c5620M c5620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5620t_closed)⟩
noncomputable def c5621M : Machine 4 := unpackMachine4 23752671217
noncomputable def c5621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f20fc8032c334ccd03cb0f1003403100c3c3003c40cd
noncomputable def c5621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f38c3330ff0ce0f3b00e3fc800e033b3ce
noncomputable def c5621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5621tl c5621tr
noncomputable def c5621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5621t⟩
theorem c5621tl_closed : every (GhostNGram.checkLocal c5621M c5621S 1) c5621tl.values = true := by
  decide +kernel
theorem c5621tr_closed : every (GhostNGram.checkLocal c5621M c5621S 1) c5621tr.values = true := by
  decide +kernel
theorem c5621t_closed : every (GhostNGram.checkLocal c5621M c5621S 1) c5621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5621tl c5621tr (by decide +kernel) c5621tl_closed c5621tr_closed
noncomputable def c5621 : VerifiedNonhalting4 := ⟨c5621M,
  GhostNGram.check_neverHalts c5621M c5621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5621t_closed)⟩
noncomputable def c5622M : Machine 4 := unpackMachine4 23112679217
noncomputable def c5622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0f3800300fc0f20fc800d00c00f103340ce
noncomputable def c5622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5622t⟩
theorem c5622t_closed : every (GhostNGram.checkLocal c5622M c5622S 1) c5622t.values = true := by
  decide +kernel
noncomputable def c5622 : VerifiedNonhalting4 := ⟨c5622M,
  GhostNGram.check_neverHalts c5622M c5622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5622t_closed)⟩
noncomputable def c5623M : Machine 4 := unpackMachine4 23752679217
noncomputable def c5623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc03303383ce00fc0cd03c80f100c0c3000343f2
noncomputable def c5623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5623t⟩
theorem c5623t_closed : every (GhostNGram.checkLocal c5623M c5623S 1) c5623t.values = true := by
  decide +kernel
noncomputable def c5623 : VerifiedNonhalting4 := ⟨c5623M,
  GhostNGram.check_neverHalts c5623M c5623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5623t_closed)⟩
noncomputable def c5624M : Machine 4 := unpackMachine4 23112751217
noncomputable def c5624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f230c80fdc3f4cf2f3c70f133c703100c303003c703d
noncomputable def c5624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc033f3bfcef0ffcce0f38c0e3fcbff2333b3ce
noncomputable def c5624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5624tl c5624tr
noncomputable def c5624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5624t⟩
theorem c5624tl_closed : every (GhostNGram.checkLocal c5624M c5624S 1) c5624tl.values = true := by
  decide +kernel
theorem c5624tr_closed : every (GhostNGram.checkLocal c5624M c5624S 1) c5624tr.values = true := by
  decide +kernel
theorem c5624t_closed : every (GhostNGram.checkLocal c5624M c5624S 1) c5624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5624tl c5624tr (by decide +kernel) c5624tl_closed c5624tr_closed
noncomputable def c5624 : VerifiedNonhalting4 := ⟨c5624M,
  GhostNGram.check_neverHalts c5624M c5624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5624t_closed)⟩
noncomputable def c5625M : Machine 4 := unpackMachine4 23752751217
noncomputable def c5625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f230c8cfdf3f4cf203f70f1c0f703100c3c3003c70fd
noncomputable def c5625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccfceff3bc3f0f38ccef338c0e3fcbff2f03b3ce
noncomputable def c5625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5625tl c5625tr
noncomputable def c5625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5625t⟩
theorem c5625tl_closed : every (GhostNGram.checkLocal c5625M c5625S 1) c5625tl.values = true := by
  decide +kernel
theorem c5625tr_closed : every (GhostNGram.checkLocal c5625M c5625S 1) c5625tr.values = true := by
  decide +kernel
theorem c5625t_closed : every (GhostNGram.checkLocal c5625M c5625S 1) c5625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5625tl c5625tr (by decide +kernel) c5625tl_closed c5625tr_closed
noncomputable def c5625 : VerifiedNonhalting4 := ⟨c5625M,
  GhostNGram.check_neverHalts c5625M c5625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5625t_closed)⟩
noncomputable def c5626M : Machine 4 := unpackMachine4 23112759217
noncomputable def c5626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03383ce300c03d03f40f100c303033c43f2
noncomputable def c5626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5626t⟩
theorem c5626t_closed : every (GhostNGram.checkLocal c5626M c5626S 1) c5626t.values = true := by
  decide +kernel
noncomputable def c5626 : VerifiedNonhalting4 := ⟨c5626M,
  GhostNGram.check_neverHalts c5626M c5626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5626t_closed)⟩
noncomputable def c5627M : Machine 4 := unpackMachine4 23752759217
noncomputable def c5627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80fdc3f4cfdc3c403d00c3c3003c703d
noncomputable def c5627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3330ffc3f0f3b3ce033b0ce3338fce
noncomputable def c5627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5627tl c5627tr
noncomputable def c5627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5627t⟩
theorem c5627tl_closed : every (GhostNGram.checkLocal c5627M c5627S 1) c5627tl.values = true := by
  decide +kernel
theorem c5627tr_closed : every (GhostNGram.checkLocal c5627M c5627S 1) c5627tr.values = true := by
  decide +kernel
theorem c5627t_closed : every (GhostNGram.checkLocal c5627M c5627S 1) c5627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5627tl c5627tr (by decide +kernel) c5627tl_closed c5627tr_closed
noncomputable def c5627 : VerifiedNonhalting4 := ⟨c5627M,
  GhostNGram.check_neverHalts c5627M c5627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5627t_closed)⟩
noncomputable def c5628M : Machine 4 := unpackMachine4 23115847217
noncomputable def c5628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0333fc00e03383ce33c403200c303003c43f2
noncomputable def c5628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5628t⟩
theorem c5628t_closed : every (GhostNGram.checkLocal c5628M c5628S 1) c5628t.values = true := by
  decide +kernel
noncomputable def c5628 : VerifiedNonhalting4 := ⟨c5628M,
  GhostNGram.check_neverHalts c5628M c5628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5628t_closed)⟩
noncomputable def c5629M : Machine 4 := unpackMachine4 23179847217
noncomputable def c5629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x383f2cfc8ff2c3c403200c303103c4cf2
noncomputable def c5629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc03f0fccff0f3b3ce033b0ce3338fce
noncomputable def c5629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5629tl c5629tr
noncomputable def c5629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5629t⟩
theorem c5629tl_closed : every (GhostNGram.checkLocal c5629M c5629S 1) c5629tl.values = true := by
  decide +kernel
theorem c5629tr_closed : every (GhostNGram.checkLocal c5629M c5629S 1) c5629tr.values = true := by
  decide +kernel
theorem c5629t_closed : every (GhostNGram.checkLocal c5629M c5629S 1) c5629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5629tl c5629tr (by decide +kernel) c5629tl_closed c5629tr_closed
noncomputable def c5629 : VerifiedNonhalting4 := ⟨c5629M,
  GhostNGram.check_neverHalts c5629M c5629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5629t_closed)⟩
noncomputable def c5630M : Machine 4 := unpackMachine4 23755863217
noncomputable def c5630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8ccd00c80f203c70f100c3c3000c700d
noncomputable def c5630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfce30ccc3fc3383ce3fc800e033b3ce
noncomputable def c5630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5630tl c5630tr
noncomputable def c5630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5630t⟩
theorem c5630tl_closed : every (GhostNGram.checkLocal c5630M c5630S 1) c5630tl.values = true := by
  decide +kernel
theorem c5630tr_closed : every (GhostNGram.checkLocal c5630M c5630S 1) c5630tr.values = true := by
  decide +kernel
theorem c5630t_closed : every (GhostNGram.checkLocal c5630M c5630S 1) c5630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5630tl c5630tr (by decide +kernel) c5630tl_closed c5630tr_closed
noncomputable def c5630 : VerifiedNonhalting4 := ⟨c5630M,
  GhostNGram.check_neverHalts c5630M c5630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5630t_closed)⟩
noncomputable def c5631M : Machine 4 := unpackMachine4 23755871217
noncomputable def c5631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff200c83f2cfcb0f100c3c3003c4ccd
noncomputable def c5631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f38c3333fc3cec0380cec33b3ce
noncomputable def c5631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5631tl c5631tr
noncomputable def c5631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5631t⟩
theorem c5631tl_closed : every (GhostNGram.checkLocal c5631M c5631S 1) c5631tl.values = true := by
  decide +kernel
theorem c5631tr_closed : every (GhostNGram.checkLocal c5631M c5631S 1) c5631tr.values = true := by
  decide +kernel
theorem c5631t_closed : every (GhostNGram.checkLocal c5631M c5631S 1) c5631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5631tl c5631tr (by decide +kernel) c5631tl_closed c5631tr_closed
noncomputable def c5631 : VerifiedNonhalting4 := ⟨c5631M,
  GhostNGram.check_neverHalts c5631M c5631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5631t_closed)⟩
noncomputable def c5632M : Machine 4 := unpackMachine4 23755879217
noncomputable def c5632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20038cf20fcb3f2c3c4ccd00c3c3003c4032
noncomputable def c5632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33c0ffc3f0f3b3ce033b0ce3338fce
noncomputable def c5632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5632tl c5632tr
noncomputable def c5632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5632t⟩
theorem c5632tl_closed : every (GhostNGram.checkLocal c5632M c5632S 1) c5632tl.values = true := by
  decide +kernel
theorem c5632tr_closed : every (GhostNGram.checkLocal c5632M c5632S 1) c5632tr.values = true := by
  decide +kernel
theorem c5632t_closed : every (GhostNGram.checkLocal c5632M c5632S 1) c5632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5632tl c5632tr (by decide +kernel) c5632tl_closed c5632tr_closed
noncomputable def c5632 : VerifiedNonhalting4 := ⟨c5632M,
  GhostNGram.check_neverHalts c5632M c5632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5632t_closed)⟩
noncomputable def c5633M : Machine 4 := unpackMachine4 23755911217
noncomputable def c5633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fccff0f3830e0338c330fc803203c80f100c3c30333400e
noncomputable def c5633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5633t⟩
theorem c5633t_closed : every (GhostNGram.checkLocal c5633M c5633S 1) c5633t.values = true := by
  decide +kernel
noncomputable def c5633 : VerifiedNonhalting4 := ⟨c5633M,
  GhostNGram.check_neverHalts c5633M c5633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5633t_closed)⟩
noncomputable def c5634M : Machine 4 := unpackMachine4 23755919217
noncomputable def c5634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xe003c80cf200fc830cd000c0f030003c40032
noncomputable def c5634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc033f0ccfc3033003380cce00f38303f
noncomputable def c5634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c5634tl c5634tr
noncomputable def c5634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c5634t⟩
theorem c5634tl_closed : every (GhostNGram.checkLocal c5634M c5634S 2) c5634tl.values = true := by
  decide +kernel
theorem c5634tr_closed : every (GhostNGram.checkLocal c5634M c5634S 2) c5634tr.values = true := by
  decide +kernel
theorem c5634t_closed : every (GhostNGram.checkLocal c5634M c5634S 2) c5634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c5634tl c5634tr (by decide +kernel) c5634tl_closed c5634tr_closed
noncomputable def c5634 : VerifiedNonhalting4 := ⟨c5634M,
  GhostNGram.check_neverHalts c5634M c5634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5634t_closed)⟩
noncomputable def c5635M : Machine 4 := unpackMachine4 23755943217
noncomputable def c5635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2f3f4032cfcb0f1f0f7c3100c3c3003c4cfd
noncomputable def c5635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce30cfcce0f3b0cec0380ce333b3ce
noncomputable def c5635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5635tl c5635tr
noncomputable def c5635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5635t⟩
theorem c5635tl_closed : every (GhostNGram.checkLocal c5635M c5635S 1) c5635tl.values = true := by
  decide +kernel
theorem c5635tr_closed : every (GhostNGram.checkLocal c5635M c5635S 1) c5635tr.values = true := by
  decide +kernel
theorem c5635t_closed : every (GhostNGram.checkLocal c5635M c5635S 1) c5635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5635tl c5635tr (by decide +kernel) c5635tl_closed c5635tr_closed
noncomputable def c5635 : VerifiedNonhalting4 := ⟨c5635M,
  GhostNGram.check_neverHalts c5635M c5635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5635t_closed)⟩
noncomputable def c5636M : Machine 4 := unpackMachine4 23755951217
noncomputable def c5636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8032c0c83f2c3c4cfd00c3c3003c7cfd
noncomputable def c5636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c33c3383ce003bc0e033b3ce
noncomputable def c5636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5636tl c5636tr
noncomputable def c5636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5636t⟩
theorem c5636tl_closed : every (GhostNGram.checkLocal c5636M c5636S 1) c5636tl.values = true := by
  decide +kernel
theorem c5636tr_closed : every (GhostNGram.checkLocal c5636M c5636S 1) c5636tr.values = true := by
  decide +kernel
theorem c5636t_closed : every (GhostNGram.checkLocal c5636M c5636S 1) c5636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5636tl c5636tr (by decide +kernel) c5636tl_closed c5636tr_closed
noncomputable def c5636 : VerifiedNonhalting4 := ⟨c5636M,
  GhostNGram.check_neverHalts c5636M c5636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5636t_closed)⟩
noncomputable def c5637M : Machine 4 := unpackMachine4 23755959217
noncomputable def c5637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x383f2cfc8ff2c3c4cfd00c3c3003c4032
noncomputable def c5637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc33f0fccff0f3b3ce033b0ce3338fce
noncomputable def c5637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5637tl c5637tr
noncomputable def c5637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5637t⟩
theorem c5637tl_closed : every (GhostNGram.checkLocal c5637M c5637S 1) c5637tl.values = true := by
  decide +kernel
theorem c5637tr_closed : every (GhostNGram.checkLocal c5637M c5637S 1) c5637tr.values = true := by
  decide +kernel
theorem c5637t_closed : every (GhostNGram.checkLocal c5637M c5637S 1) c5637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5637tl c5637tr (by decide +kernel) c5637tl_closed c5637tr_closed
noncomputable def c5637 : VerifiedNonhalting4 := ⟨c5637M,
  GhostNGram.check_neverHalts c5637M c5637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5637t_closed)⟩
noncomputable def c5638M : Machine 4 := unpackMachine4 23755983217
noncomputable def c5638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3800e0338c3300c8cfd0ff40f100c3c300fc43f2
noncomputable def c5638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5638t⟩
theorem c5638t_closed : every (GhostNGram.checkLocal c5638M c5638S 1) c5638t.values = true := by
  decide +kernel
noncomputable def c5638 : VerifiedNonhalting4 := ⟨c5638M,
  GhostNGram.check_neverHalts c5638M c5638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5638t_closed)⟩
noncomputable def c5639M : Machine 4 := unpackMachine4 23755991217
noncomputable def c5639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc00e03383ce33f403200c3c3003c43f2
noncomputable def c5639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5639t⟩
theorem c5639t_closed : every (GhostNGram.checkLocal c5639M c5639S 1) c5639t.values = true := by
  decide +kernel
noncomputable def c5639 : VerifiedNonhalting4 := ⟨c5639M,
  GhostNGram.check_neverHalts c5639M c5639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5639t_closed)⟩
noncomputable def c5640M : Machine 4 := unpackMachine4 23755999217
noncomputable def c5640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcc3303383ce33fc0320fc80f100c3c3033f400e
noncomputable def c5640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5640t⟩
theorem c5640t_closed : every (GhostNGram.checkLocal c5640M c5640S 1) c5640t.values = true := by
  decide +kernel
noncomputable def c5640 : VerifiedNonhalting4 := ⟨c5640M,
  GhostNGram.check_neverHalts c5640M c5640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5640t_closed)⟩
noncomputable def c5641M : Machine 4 := unpackMachine4 23819847217
noncomputable def c5641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe0fcb3f23fcb0f100c3c3103c4032
noncomputable def c5641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f38c3333fc3ce033b0ce333b3ce
noncomputable def c5641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5641tl c5641tr
noncomputable def c5641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5641t⟩
theorem c5641tl_closed : every (GhostNGram.checkLocal c5641M c5641S 1) c5641tl.values = true := by
  decide +kernel
theorem c5641tr_closed : every (GhostNGram.checkLocal c5641M c5641S 1) c5641tr.values = true := by
  decide +kernel
theorem c5641t_closed : every (GhostNGram.checkLocal c5641M c5641S 1) c5641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5641tl c5641tr (by decide +kernel) c5641tl_closed c5641tr_closed
noncomputable def c5641 : VerifiedNonhalting4 := ⟨c5641M,
  GhostNGram.check_neverHalts c5641M c5641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5641t_closed)⟩
noncomputable def c5642M : Machine 4 := unpackMachine4 23195895217
noncomputable def c5642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc34f3000c0c300cc00f1
noncomputable def c5642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333fc3cecf343320fc8cc3
noncomputable def c5642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5642tl c5642tr
noncomputable def c5642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5642t⟩
theorem c5642tl_closed : every (GhostNGram.checkLocal c5642M c5642S 1) c5642tl.values = true := by
  decide +kernel
theorem c5642tr_closed : every (GhostNGram.checkLocal c5642M c5642S 1) c5642tr.values = true := by
  decide +kernel
theorem c5642t_closed : every (GhostNGram.checkLocal c5642M c5642S 1) c5642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5642tl c5642tr (by decide +kernel) c5642tl_closed c5642tr_closed
noncomputable def c5642 : VerifiedNonhalting4 := ⟨c5642M,
  GhostNGram.check_neverHalts c5642M c5642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5642t_closed)⟩
noncomputable def c5643M : Machine 4 := unpackMachine4 23195975217
noncomputable def c5643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f43f1c0f4ff000c0cf00fc00f1
noncomputable def c5643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333fc3cecff43320fc8cc3
noncomputable def c5643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5643tl c5643tr
noncomputable def c5643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5643t⟩
theorem c5643tl_closed : every (GhostNGram.checkLocal c5643M c5643S 1) c5643tl.values = true := by
  decide +kernel
theorem c5643tr_closed : every (GhostNGram.checkLocal c5643M c5643S 1) c5643tr.values = true := by
  decide +kernel
theorem c5643t_closed : every (GhostNGram.checkLocal c5643M c5643S 1) c5643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5643tl c5643tr (by decide +kernel) c5643tl_closed c5643tr_closed
noncomputable def c5643 : VerifiedNonhalting4 := ⟨c5643M,
  GhostNGram.check_neverHalts c5643M c5643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5643t_closed)⟩
noncomputable def c5644M : Machine 4 := unpackMachine4 23771847337
noncomputable def c5644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3ce0cc83f233cffccfc33cccf0300300030c0c3c300f1
noncomputable def c5644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5644t⟩
theorem c5644t_closed : every (GhostNGram.checkLocal c5644M c5644S 1) c5644t.values = true := by
  decide +kernel
noncomputable def c5644 : VerifiedNonhalting4 := ⟨c5644M,
  GhostNGram.check_neverHalts c5644M c5644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5644t_closed)⟩
noncomputable def c5645M : Machine 4 := unpackMachine4 23771847397
noncomputable def c5645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff30f38cf330fc3f203c4332f330030f033f0cff300ce
noncomputable def c5645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5645t⟩
theorem c5645t_closed : every (GhostNGram.checkLocal c5645M c5645S 1) c5645t.values = true := by
  decide +kernel
noncomputable def c5645 : VerifiedNonhalting4 := ⟨c5645M,
  GhostNGram.check_neverHalts c5645M c5645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5645t_closed)⟩
noncomputable def c5646M : Machine 4 := unpackMachine4 23771847537
noncomputable def c5646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c5646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fc3ce0fc43320fc8cf3
noncomputable def c5646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5646tl c5646tr
noncomputable def c5646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5646t⟩
theorem c5646tl_closed : every (GhostNGram.checkLocal c5646M c5646S 1) c5646tl.values = true := by
  decide +kernel
theorem c5646tr_closed : every (GhostNGram.checkLocal c5646M c5646S 1) c5646tr.values = true := by
  decide +kernel
theorem c5646t_closed : every (GhostNGram.checkLocal c5646M c5646S 1) c5646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5646tl c5646tr (by decide +kernel) c5646tl_closed c5646tr_closed
noncomputable def c5646 : VerifiedNonhalting4 := ⟨c5646M,
  GhostNGram.check_neverHalts c5646M c5646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5646t_closed)⟩
noncomputable def c5647M : Machine 4 := unpackMachine4 23771847597
noncomputable def c5647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f38cf33fcc0f10ccbcfc00c3c3cfff03f2
noncomputable def c5647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5647t⟩
theorem c5647t_closed : every (GhostNGram.checkLocal c5647M c5647S 1) c5647t.values = true := by
  decide +kernel
noncomputable def c5647 : VerifiedNonhalting4 := ⟨c5647M,
  GhostNGram.check_neverHalts c5647M c5647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5647t_closed)⟩
noncomputable def c5648M : Machine 4 := unpackMachine4 23077471277
noncomputable def c5648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80cdc3343f2f3300f100c0c3033330f1
noncomputable def c5648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3feffc803ec0fb3fe
noncomputable def c5648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5648tl c5648tr
noncomputable def c5648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5648t⟩
theorem c5648tl_closed : every (GhostNGram.checkLocal c5648M c5648S 1) c5648tl.values = true := by
  decide +kernel
theorem c5648tr_closed : every (GhostNGram.checkLocal c5648M c5648S 1) c5648tr.values = true := by
  decide +kernel
theorem c5648t_closed : every (GhostNGram.checkLocal c5648M c5648S 1) c5648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5648tl c5648tr (by decide +kernel) c5648tl_closed c5648tr_closed
noncomputable def c5648 : VerifiedNonhalting4 := ⟨c5648M,
  GhostNGram.check_neverHalts c5648M c5648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5648t_closed)⟩
noncomputable def c5649M : Machine 4 := unpackMachine4 23077495277
noncomputable def c5649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33000f1ccfc33ff00c3303f30cc3c00330000c330300ccc33cf0
noncomputable def c5649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fcc33e33cf803fe33f3403f2303340ccd30f34c03e
noncomputable def c5649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c5649tl c5649tr
noncomputable def c5649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c5649t⟩
theorem c5649tl_closed : every (GhostNGram.checkLocal c5649M c5649S 2) c5649tl.values = true := by
  decide +kernel
theorem c5649tr_closed : every (GhostNGram.checkLocal c5649M c5649S 2) c5649tr.values = true := by
  decide +kernel
theorem c5649t_closed : every (GhostNGram.checkLocal c5649M c5649S 2) c5649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c5649tl c5649tr (by decide +kernel) c5649tl_closed c5649tr_closed
noncomputable def c5649 : VerifiedNonhalting4 := ⟨c5649M,
  GhostNGram.check_neverHalts c5649M c5649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5649t_closed)⟩
noncomputable def c5650M : Machine 4 := unpackMachine4 23077551277
noncomputable def c5650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43f203f70fd33f7ccc03c7c3000c0c3033330f1
noncomputable def c5650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffe30fbc3e3fcbff2c0f83fe
noncomputable def c5650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5650tl c5650tr
noncomputable def c5650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5650t⟩
theorem c5650tl_closed : every (GhostNGram.checkLocal c5650M c5650S 1) c5650tl.values = true := by
  decide +kernel
theorem c5650tr_closed : every (GhostNGram.checkLocal c5650M c5650S 1) c5650tr.values = true := by
  decide +kernel
theorem c5650t_closed : every (GhostNGram.checkLocal c5650M c5650S 1) c5650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5650tl c5650tr (by decide +kernel) c5650tl_closed c5650tr_closed
noncomputable def c5650 : VerifiedNonhalting4 := ⟨c5650M,
  GhostNGram.check_neverHalts c5650M c5650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5650t_closed)⟩
noncomputable def c5651M : Machine 4 := unpackMachine4 23077575277
noncomputable def c5651tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d1335cd6e12e480735b88d1201cd6e12e4cd735b8000135cc6000088003a34000000006012e480001808d120000600008ae63a34
noncomputable def c5651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa25c000e69400000032810000b98ca05c9700039a58d12b9add3000880735d04b9239add323448e6b74c4b92b9add30008cd735d0
noncomputable def c5651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298288097100) c5651tll c5651tlr
noncomputable def c5651trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13194e080000e6b9c50000b9ae7140000065382725cb9ae6968972e6b9a5725c39ae6968970e6b9a5046839ae69411a2e6b9a5
noncomputable def c5651trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb98da5dc974d734aea25d35cd2b80038003697000131b6279c9700734ae0468000123811a4d7348e000001b627a89700734ae
noncomputable def c5651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964679103630) c5651trl c5651trr
noncomputable def c5651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75698813349) c5651tl c5651tr
noncomputable def c5651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135cc039ae6b1cd6b98c0018000), (unpackWindows 7 3 5 0x8d0008d12e725d1a252e48000), c5651t⟩
theorem c5651tll_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651tll.values = true := by
  decide +kernel
theorem c5651tlr_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651tlr.values = true := by
  decide +kernel
theorem c5651tl_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298288097100) c5651tll c5651tlr (by decide +kernel) c5651tll_closed c5651tlr_closed
theorem c5651trl_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651trl.values = true := by
  decide +kernel
theorem c5651trr_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651trr.values = true := by
  decide +kernel
theorem c5651tr_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964679103630) c5651trl c5651trr (by decide +kernel) c5651trl_closed c5651trr_closed
theorem c5651t_closed : every (GhostNGram.checkLocal c5651M c5651S 2) c5651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75698813349) c5651tl c5651tr (by decide +kernel) c5651tl_closed c5651tr_closed
noncomputable def c5651 : VerifiedNonhalting4 := ⟨c5651M,
  GhostNGram.check_neverHalts c5651M c5651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5651t_closed)⟩
noncomputable def c5652M : Machine 4 := unpackMachine4 23077591277
noncomputable def c5652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f7ccc00c0c3033300f1
noncomputable def c5652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3fe3fcbff2c0fb3fe
noncomputable def c5652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5652tl c5652tr
noncomputable def c5652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5652t⟩
theorem c5652tl_closed : every (GhostNGram.checkLocal c5652M c5652S 1) c5652tl.values = true := by
  decide +kernel
theorem c5652tr_closed : every (GhostNGram.checkLocal c5652M c5652S 1) c5652tr.values = true := by
  decide +kernel
theorem c5652t_closed : every (GhostNGram.checkLocal c5652M c5652S 1) c5652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5652tl c5652tr (by decide +kernel) c5652tl_closed c5652tr_closed
noncomputable def c5652 : VerifiedNonhalting4 := ⟨c5652M,
  GhostNGram.check_neverHalts c5652M c5652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5652t_closed)⟩
noncomputable def c5653M : Machine 4 := unpackMachine4 23205447297
noncomputable def c5653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233c80f2c3cbcf203c7ccc00c7c0c00c0c0c33330f1
noncomputable def c5653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ff003c0ffc3f3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c5653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5653tl c5653tr
noncomputable def c5653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5653t⟩
theorem c5653tl_closed : every (GhostNGram.checkLocal c5653M c5653S 1) c5653tl.values = true := by
  decide +kernel
theorem c5653tr_closed : every (GhostNGram.checkLocal c5653M c5653S 1) c5653tr.values = true := by
  decide +kernel
theorem c5653t_closed : every (GhostNGram.checkLocal c5653M c5653S 1) c5653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5653tl c5653tr (by decide +kernel) c5653tl_closed c5653tr_closed
noncomputable def c5653 : VerifiedNonhalting4 := ⟨c5653M,
  GhostNGram.check_neverHalts c5653M c5653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5653t_closed)⟩
noncomputable def c5654M : Machine 4 := unpackMachine4 23269447297
noncomputable def c5654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf2c0c8cf20fc80f1c3c4ccc00c3c0cf330032
noncomputable def c5654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff300f03ff0fcffefff83fe33fbcfecffb003
noncomputable def c5654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5654tl c5654tr
noncomputable def c5654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5654t⟩
theorem c5654tl_closed : every (GhostNGram.checkLocal c5654M c5654S 1) c5654tl.values = true := by
  decide +kernel
theorem c5654tr_closed : every (GhostNGram.checkLocal c5654M c5654S 1) c5654tr.values = true := by
  decide +kernel
theorem c5654t_closed : every (GhostNGram.checkLocal c5654M c5654S 1) c5654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5654tl c5654tr (by decide +kernel) c5654tl_closed c5654tr_closed
noncomputable def c5654 : VerifiedNonhalting4 := ⟨c5654M,
  GhostNGram.check_neverHalts c5654M c5654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5654t_closed)⟩
noncomputable def c5655M : Machine 4 := unpackMachine4 23845447297
noncomputable def c5655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf2c3c4cf20fcbccc30c7c0c00c0c0c33300f1
noncomputable def c5655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff03ffffb033f0fc3fecff8cfe03fb0fef3f8ffe
noncomputable def c5655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5655tl c5655tr
noncomputable def c5655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5655t⟩
theorem c5655tl_closed : every (GhostNGram.checkLocal c5655M c5655S 1) c5655tl.values = true := by
  decide +kernel
theorem c5655tr_closed : every (GhostNGram.checkLocal c5655M c5655S 1) c5655tr.values = true := by
  decide +kernel
theorem c5655t_closed : every (GhostNGram.checkLocal c5655M c5655S 1) c5655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5655tl c5655tr (by decide +kernel) c5655tl_closed c5655tr_closed
noncomputable def c5655 : VerifiedNonhalting4 := ⟨c5655M,
  GhostNGram.check_neverHalts c5655M c5655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5655t_closed)⟩
noncomputable def c5656M : Machine 4 := unpackMachine4 23909447297
noncomputable def c5656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf2f0c8cf20fc80f1c3c4ccc00c3c0cf330c32
noncomputable def c5656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0cf03ff0fcffefff83fe33fbcfecffb033
noncomputable def c5656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5656tl c5656tr
noncomputable def c5656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5656t⟩
theorem c5656tl_closed : every (GhostNGram.checkLocal c5656M c5656S 1) c5656tl.values = true := by
  decide +kernel
theorem c5656tr_closed : every (GhostNGram.checkLocal c5656M c5656S 1) c5656tr.values = true := by
  decide +kernel
theorem c5656t_closed : every (GhostNGram.checkLocal c5656M c5656S 1) c5656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5656tl c5656tr (by decide +kernel) c5656tl_closed c5656tr_closed
noncomputable def c5656 : VerifiedNonhalting4 := ⟨c5656M,
  GhostNGram.check_neverHalts c5656M c5656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5656t_closed)⟩
noncomputable def c5657M : Machine 4 := unpackMachine4 23077519437
noncomputable def c5657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c5657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfcc3f0cfff3ff3f80fe33f80f23f37fcd0fc83fe
noncomputable def c5657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5657tl c5657tr
noncomputable def c5657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5657t⟩
theorem c5657tl_closed : every (GhostNGram.checkLocal c5657M c5657S 1) c5657tl.values = true := by
  decide +kernel
theorem c5657tr_closed : every (GhostNGram.checkLocal c5657M c5657S 1) c5657tr.values = true := by
  decide +kernel
theorem c5657t_closed : every (GhostNGram.checkLocal c5657M c5657S 1) c5657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5657tl c5657tr (by decide +kernel) c5657tl_closed c5657tr_closed
noncomputable def c5657 : VerifiedNonhalting4 := ⟨c5657M,
  GhostNGram.check_neverHalts c5657M c5657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5657t_closed)⟩
noncomputable def c5658M : Machine 4 := unpackMachine4 23077599437
noncomputable def c5658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c5658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffe0fc83fe3ff8cff
noncomputable def c5658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5658tl c5658tr
noncomputable def c5658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5658t⟩
theorem c5658tl_closed : every (GhostNGram.checkLocal c5658M c5658S 1) c5658tl.values = true := by
  decide +kernel
theorem c5658tr_closed : every (GhostNGram.checkLocal c5658M c5658S 1) c5658tr.values = true := by
  decide +kernel
theorem c5658t_closed : every (GhostNGram.checkLocal c5658M c5658S 1) c5658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5658tl c5658tr (by decide +kernel) c5658tl_closed c5658tr_closed
noncomputable def c5658 : VerifiedNonhalting4 := ⟨c5658M,
  GhostNGram.check_neverHalts c5658M c5658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5658t_closed)⟩
noncomputable def c5659M : Machine 4 := unpackMachine4 23077471477
noncomputable def c5659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343f203370cd3337cfc03c7c3000c0c3033f30f1
noncomputable def c5659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffec0fbc3e3fcbff200f83fe
noncomputable def c5659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5659tl c5659tr
noncomputable def c5659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5659t⟩
theorem c5659tl_closed : every (GhostNGram.checkLocal c5659M c5659S 1) c5659tl.values = true := by
  decide +kernel
theorem c5659tr_closed : every (GhostNGram.checkLocal c5659M c5659S 1) c5659tr.values = true := by
  decide +kernel
theorem c5659t_closed : every (GhostNGram.checkLocal c5659M c5659S 1) c5659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5659tl c5659tr (by decide +kernel) c5659tl_closed c5659tr_closed
noncomputable def c5659 : VerifiedNonhalting4 := ⟨c5659M,
  GhostNGram.check_neverHalts c5659M c5659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5659t_closed)⟩
noncomputable def c5660M : Machine 4 := unpackMachine4 23077551477
noncomputable def c5660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0f83fe03c4cfd00c3c3033f3cfd
noncomputable def c5660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5660t⟩
theorem c5660t_closed : every (GhostNGram.checkLocal c5660M c5660S 1) c5660t.values = true := by
  decide +kernel
noncomputable def c5660 : VerifiedNonhalting4 := ⟨c5660M,
  GhostNGram.check_neverHalts c5660M c5660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5660t_closed)⟩
noncomputable def c5661M : Machine 4 := unpackMachine4 23077591477
noncomputable def c5661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33fc3fe0fcbc3e3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c5661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5661t⟩
theorem c5661t_closed : every (GhostNGram.checkLocal c5661M c5661S 1) c5661t.values = true := by
  decide +kernel
noncomputable def c5661 : VerifiedNonhalting4 := ⟨c5661M,
  GhostNGram.check_neverHalts c5661M c5661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5661t_closed)⟩
noncomputable def c5662M : Machine 4 := unpackMachine4 23205447497
noncomputable def c5662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0ff8cfef3fbc03f3c80f133c8cfc00c3c3cc0c43f2
noncomputable def c5662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5662t⟩
theorem c5662t_closed : every (GhostNGram.checkLocal c5662M c5662S 1) c5662t.values = true := by
  decide +kernel
noncomputable def c5662 : VerifiedNonhalting4 := ⟨c5662M,
  GhostNGram.check_neverHalts c5662M c5662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5662t_closed)⟩
noncomputable def c5663M : Machine 4 := unpackMachine4 23269447497
noncomputable def c5663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0320fcb3f2f3f00f100c3c3c33f30f1
noncomputable def c5663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff3ffbffef3f83fecff8c03
noncomputable def c5663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5663tl c5663tr
noncomputable def c5663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5663t⟩
theorem c5663tl_closed : every (GhostNGram.checkLocal c5663M c5663S 1) c5663tl.values = true := by
  decide +kernel
theorem c5663tr_closed : every (GhostNGram.checkLocal c5663M c5663S 1) c5663tr.values = true := by
  decide +kernel
theorem c5663t_closed : every (GhostNGram.checkLocal c5663M c5663S 1) c5663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5663tl c5663tr (by decide +kernel) c5663tl_closed c5663tr_closed
noncomputable def c5663 : VerifiedNonhalting4 := ⟨c5663M,
  GhostNGram.check_neverHalts c5663M c5663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5663t_closed)⟩
noncomputable def c5664M : Machine 4 := unpackMachine4 23845447497
noncomputable def c5664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff3f83fef0cc0f10fc8cfc00c3c3cf0c4cfe
noncomputable def c5664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5664t⟩
theorem c5664t_closed : every (GhostNGram.checkLocal c5664M c5664S 1) c5664t.values = true := by
  decide +kernel
noncomputable def c5664 : VerifiedNonhalting4 := ⟨c5664M,
  GhostNGram.check_neverHalts c5664M c5664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5664t_closed)⟩
noncomputable def c5665M : Machine 4 := unpackMachine4 23909447497
noncomputable def c5665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff3f83fef0cfc320fc8cfc00c3c3c03c4cfe
noncomputable def c5665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5665t⟩
theorem c5665t_closed : every (GhostNGram.checkLocal c5665M c5665S 1) c5665t.values = true := by
  decide +kernel
noncomputable def c5665 : VerifiedNonhalting4 := ⟨c5665M,
  GhostNGram.check_neverHalts c5665M c5665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5665t_closed)⟩
noncomputable def c5666M : Machine 4 := unpackMachine4 23144671217
noncomputable def c5666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f23034ccdf3370f133c4c3100c303003c7cf1
noncomputable def c5666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe300f0fe0ffb03e3fcbff203fb3fe
noncomputable def c5666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5666tl c5666tr
noncomputable def c5666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5666t⟩
theorem c5666tl_closed : every (GhostNGram.checkLocal c5666M c5666S 1) c5666tl.values = true := by
  decide +kernel
theorem c5666tr_closed : every (GhostNGram.checkLocal c5666M c5666S 1) c5666tr.values = true := by
  decide +kernel
theorem c5666t_closed : every (GhostNGram.checkLocal c5666M c5666S 1) c5666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5666tl c5666tr (by decide +kernel) c5666tl_closed c5666tr_closed
noncomputable def c5666 : VerifiedNonhalting4 := ⟨c5666M,
  GhostNGram.check_neverHalts c5666M c5666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5666t_closed)⟩
noncomputable def c5667M : Machine 4 := unpackMachine4 23784671217
noncomputable def c5667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8ccdf33703203c70f100c3c3030c4c0d
noncomputable def c5667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff8c33c3f83feffcb03e03fb3fe
noncomputable def c5667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5667tl c5667tr
noncomputable def c5667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5667t⟩
theorem c5667tl_closed : every (GhostNGram.checkLocal c5667M c5667S 1) c5667tl.values = true := by
  decide +kernel
theorem c5667tr_closed : every (GhostNGram.checkLocal c5667M c5667S 1) c5667tr.values = true := by
  decide +kernel
theorem c5667t_closed : every (GhostNGram.checkLocal c5667M c5667S 1) c5667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5667tl c5667tr (by decide +kernel) c5667tl_closed c5667tr_closed
noncomputable def c5667 : VerifiedNonhalting4 := ⟨c5667M,
  GhostNGram.check_neverHalts c5667M c5667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5667t_closed)⟩
noncomputable def c5668M : Machine 4 := unpackMachine4 23144679217
noncomputable def c5668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf2f3c83f2f034ccd00c00f1c3c7ccd
noncomputable def c5668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff003c0ffc3fcff8ffe33fbcfe0ffbffe
noncomputable def c5668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5668tl c5668tr
noncomputable def c5668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5668t⟩
theorem c5668tl_closed : every (GhostNGram.checkLocal c5668M c5668S 1) c5668tl.values = true := by
  decide +kernel
theorem c5668tr_closed : every (GhostNGram.checkLocal c5668M c5668S 1) c5668tr.values = true := by
  decide +kernel
theorem c5668t_closed : every (GhostNGram.checkLocal c5668M c5668S 1) c5668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5668tl c5668tr (by decide +kernel) c5668tl_closed c5668tr_closed
noncomputable def c5668 : VerifiedNonhalting4 := ⟨c5668M,
  GhostNGram.check_neverHalts c5668M c5668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5668t_closed)⟩
noncomputable def c5669M : Machine 4 := unpackMachine4 23784679217
noncomputable def c5669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb0f2f3340f233cb0cdf0340cdc3c403030c00f13034ccd
noncomputable def c5669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ff03fc0cc03f30fcffe0ffb3fe33fbff203fb0fef3fbffe
noncomputable def c5669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5669tl c5669tr
noncomputable def c5669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5669t⟩
theorem c5669tl_closed : every (GhostNGram.checkLocal c5669M c5669S 1) c5669tl.values = true := by
  decide +kernel
theorem c5669tr_closed : every (GhostNGram.checkLocal c5669M c5669S 1) c5669tr.values = true := by
  decide +kernel
theorem c5669t_closed : every (GhostNGram.checkLocal c5669M c5669S 1) c5669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5669tl c5669tr (by decide +kernel) c5669tl_closed c5669tr_closed
noncomputable def c5669 : VerifiedNonhalting4 := ⟨c5669M,
  GhostNGram.check_neverHalts c5669M c5669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5669t_closed)⟩
noncomputable def c5670M : Machine 4 := unpackMachine4 23144751217
noncomputable def c5670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c5670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3ffbffef00fcfe0fcbc3e33f83fe
noncomputable def c5670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5670tl c5670tr
noncomputable def c5670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5670t⟩
theorem c5670tl_closed : every (GhostNGram.checkLocal c5670M c5670S 1) c5670tl.values = true := by
  decide +kernel
theorem c5670tr_closed : every (GhostNGram.checkLocal c5670M c5670S 1) c5670tr.values = true := by
  decide +kernel
theorem c5670t_closed : every (GhostNGram.checkLocal c5670M c5670S 1) c5670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5670tl c5670tr (by decide +kernel) c5670tl_closed c5670tr_closed
noncomputable def c5670 : VerifiedNonhalting4 := ⟨c5670M,
  GhostNGram.check_neverHalts c5670M c5670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5670t_closed)⟩
noncomputable def c5671M : Machine 4 := unpackMachine4 23784751217
noncomputable def c5671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbc3333f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c5671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5671t⟩
theorem c5671t_closed : every (GhostNGram.checkLocal c5671M c5671S 1) c5671t.values = true := by
  decide +kernel
noncomputable def c5671 : VerifiedNonhalting4 := ⟨c5671M,
  GhostNGram.check_neverHalts c5671M c5671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5671t_closed)⟩
noncomputable def c5672M : Machine 4 := unpackMachine4 23144759217
noncomputable def c5672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f4cf100c303003c7cf1
noncomputable def c5672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc03f0fcffe33fbcfe0ffbffe
noncomputable def c5672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5672tl c5672tr
noncomputable def c5672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5672t⟩
theorem c5672tl_closed : every (GhostNGram.checkLocal c5672M c5672S 1) c5672tl.values = true := by
  decide +kernel
theorem c5672tr_closed : every (GhostNGram.checkLocal c5672M c5672S 1) c5672tr.values = true := by
  decide +kernel
theorem c5672t_closed : every (GhostNGram.checkLocal c5672M c5672S 1) c5672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5672tl c5672tr (by decide +kernel) c5672tl_closed c5672tr_closed
noncomputable def c5672 : VerifiedNonhalting4 := ⟨c5672M,
  GhostNGram.check_neverHalts c5672M c5672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5672t_closed)⟩
noncomputable def c5673M : Machine 4 := unpackMachine4 23784759217
noncomputable def c5673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3fe33fbcfef0cccfdf3f40f100c3c30f0f43f2
noncomputable def c5673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5673t⟩
theorem c5673t_closed : every (GhostNGram.checkLocal c5673M c5673S 1) c5673t.values = true := by
  decide +kernel
noncomputable def c5673 : VerifiedNonhalting4 := ⟨c5673M,
  GhostNGram.check_neverHalts c5673M c5673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5673t_closed)⟩
noncomputable def c5674M : Machine 4 := unpackMachine4 23147847217
noncomputable def c5674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfffffbc030ff8cfef3f8ffe0fcbcf1f0c80f100c303033c7c3e
noncomputable def c5674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5674t⟩
theorem c5674t_closed : every (GhostNGram.checkLocal c5674M c5674S 1) c5674t.values = true := by
  decide +kernel
noncomputable def c5674 : VerifiedNonhalting4 := ⟨c5674M,
  GhostNGram.check_neverHalts c5674M c5674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5674t_closed)⟩
noncomputable def c5675M : Machine 4 := unpackMachine4 23211847217
noncomputable def c5675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0ff8cfef3fbc030fc8cf2f3c80f100c3031f0cbc3e
noncomputable def c5675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5675t⟩
theorem c5675t_closed : every (GhostNGram.checkLocal c5675M c5675S 1) c5675t.values = true := by
  decide +kernel
noncomputable def c5675 : VerifiedNonhalting4 := ⟨c5675M,
  GhostNGram.check_neverHalts c5675M c5675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5675t_closed)⟩
noncomputable def c5676M : Machine 4 := unpackMachine4 23467847337
noncomputable def c5676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccfff0f8cfe0ff80f1f0c8c0c00c000cf0303f2
noncomputable def c5676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5676t⟩
theorem c5676t_closed : every (GhostNGram.checkLocal c5676M c5676S 1) c5676t.values = true := by
  decide +kernel
noncomputable def c5676 : VerifiedNonhalting4 := ⟨c5676M,
  GhostNGram.check_neverHalts c5676M c5676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5676t_closed)⟩
noncomputable def c5677M : Machine 4 := unpackMachine4 23467847397
noncomputable def c5677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c83f230f80f100c0c0cf033c32
noncomputable def c5677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc0333fbcfe0ff803f
noncomputable def c5677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5677tl c5677tr
noncomputable def c5677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5677t⟩
theorem c5677tl_closed : every (GhostNGram.checkLocal c5677M c5677S 1) c5677tl.values = true := by
  decide +kernel
theorem c5677tr_closed : every (GhostNGram.checkLocal c5677M c5677S 1) c5677tr.values = true := by
  decide +kernel
theorem c5677t_closed : every (GhostNGram.checkLocal c5677M c5677S 1) c5677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5677tl c5677tr (by decide +kernel) c5677tl_closed c5677tr_closed
noncomputable def c5677 : VerifiedNonhalting4 := ⟨c5677M,
  GhostNGram.check_neverHalts c5677M c5677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5677t_closed)⟩
noncomputable def c5678M : Machine 4 := unpackMachine4 23467847537
noncomputable def c5678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c5678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefffbc0333fbcfef0c83f2f0f83fe
noncomputable def c5678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5678tl c5678tr
noncomputable def c5678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5678t⟩
theorem c5678tl_closed : every (GhostNGram.checkLocal c5678M c5678S 1) c5678tl.values = true := by
  decide +kernel
theorem c5678tr_closed : every (GhostNGram.checkLocal c5678M c5678S 1) c5678tr.values = true := by
  decide +kernel
theorem c5678t_closed : every (GhostNGram.checkLocal c5678M c5678S 1) c5678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5678tl c5678tr (by decide +kernel) c5678tl_closed c5678tr_closed
noncomputable def c5678 : VerifiedNonhalting4 := ⟨c5678M,
  GhostNGram.check_neverHalts c5678M c5678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5678t_closed)⟩
noncomputable def c5679M : Machine 4 := unpackMachine4 23467847597
noncomputable def c5679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffffe0ff8ffef00ccfe0fcbc3e03c403030f3c3cf0cbcfe
noncomputable def c5679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5679t⟩
theorem c5679t_closed : every (GhostNGram.checkLocal c5679M c5679S 1) c5679t.values = true := by
  decide +kernel
noncomputable def c5679 : VerifiedNonhalting4 := ⟨c5679M,
  GhostNGram.check_neverHalts c5679M c5679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5679t_closed)⟩
noncomputable def c5680M : Machine 4 := unpackMachine4 23787863217
noncomputable def c5680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3cbc3203c83f233370f1c03403100c3c3003c7ccd
noncomputable def c5680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccffefff8c3f0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c5680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5680tl c5680tr
noncomputable def c5680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5680t⟩
theorem c5680tl_closed : every (GhostNGram.checkLocal c5680M c5680S 1) c5680tl.values = true := by
  decide +kernel
theorem c5680tr_closed : every (GhostNGram.checkLocal c5680M c5680S 1) c5680tr.values = true := by
  decide +kernel
theorem c5680t_closed : every (GhostNGram.checkLocal c5680M c5680S 1) c5680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5680tl c5680tr (by decide +kernel) c5680tl_closed c5680tr_closed
noncomputable def c5680 : VerifiedNonhalting4 := ⟨c5680M,
  GhostNGram.check_neverHalts c5680M c5680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5680t_closed)⟩
noncomputable def c5681M : Machine 4 := unpackMachine4 23787871217
noncomputable def c5681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8c32f0c83f2c3c4ccd00c3c3003c7ccd
noncomputable def c5681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefffbc33f3f83fec0fbc3e33fb3fe
noncomputable def c5681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5681tl c5681tr
noncomputable def c5681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5681t⟩
theorem c5681tl_closed : every (GhostNGram.checkLocal c5681M c5681S 1) c5681tl.values = true := by
  decide +kernel
theorem c5681tr_closed : every (GhostNGram.checkLocal c5681M c5681S 1) c5681tr.values = true := by
  decide +kernel
theorem c5681t_closed : every (GhostNGram.checkLocal c5681M c5681S 1) c5681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5681tl c5681tr (by decide +kernel) c5681tl_closed c5681tr_closed
noncomputable def c5681 : VerifiedNonhalting4 := ⟨c5681M,
  GhostNGram.check_neverHalts c5681M c5681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5681t_closed)⟩
noncomputable def c5682M : Machine 4 := unpackMachine4 23787879217
noncomputable def c5682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ccd00c3c3003c7ccd
noncomputable def c5682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ff03ff0fc3fef0f8cfef3fbc33
noncomputable def c5682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5682tl c5682tr
noncomputable def c5682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5682t⟩
theorem c5682tl_closed : every (GhostNGram.checkLocal c5682M c5682S 1) c5682tl.values = true := by
  decide +kernel
theorem c5682tr_closed : every (GhostNGram.checkLocal c5682M c5682S 1) c5682tr.values = true := by
  decide +kernel
theorem c5682t_closed : every (GhostNGram.checkLocal c5682M c5682S 1) c5682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5682tl c5682tr (by decide +kernel) c5682tl_closed c5682tr_closed
noncomputable def c5682 : VerifiedNonhalting4 := ⟨c5682M,
  GhostNGram.check_neverHalts c5682M c5682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5682t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
