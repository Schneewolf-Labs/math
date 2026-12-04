import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2533M : Machine 4 := unpackMachine4 9087151217
noncomputable def c2533tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7be79ac1f34009e6b07cd03e79ac1f35f37e6b07cd9bdf9ac1f34137e6b07cd9cdf9ac1f340f7e6b07cd00019ac1f34007e6b07cd000001b267400000001809ed0000060000000032819cf6000f285ef7e6b07cd
noncomputable def c2533tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7cde3cda7b66f78f369ed04de3cda7b40f78f369ed9be601b27b40078f369ed7bde3cda7b40f9806c9ed7ce6002a7b6739800a9ed0026002a7b4139e6b07cd7ce79ac1f36739e6b07cd04e6002a7b5ef9806c9ed
noncomputable def c2533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678422439885) c2533tll c2533tlr
noncomputable def c2533trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e601e6bb9ef98079dda9be601e776a7378f35dc204de3cd7709f378f35dc203e601e7769ef78f35dc2001e3cd77080f78f35dc20026000f6c8000006538204e600036aa7398000daa7ce6000f6ca6f78f35dc2
noncomputable def c2533trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7cf6000d99defd8079b579bf601e6d5e7398f3584f04e63cd613df398f3584f03f601e6d5def98f3584f00263cd613c0f98f3584f9cf6000143e7398079aee9cf6000100c13d800050f000e000d85e6f98f3584f
noncomputable def c2533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145739315950) c2533trl c2533trr
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694973712877) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cd40018000), (unpackWindows 16 3 5 0x9cf739cdf3982739be6f7cc0f980139cdef9bc137cdef7bde07bc0078000), c2533t⟩
theorem c2533tll_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tll.values = true := by
  decide +kernel
theorem c2533tlr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlr.values = true := by
  decide +kernel
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678422439885) c2533tll c2533tlr (by decide +kernel) c2533tll_closed c2533tlr_closed
theorem c2533trl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trl.values = true := by
  decide +kernel
theorem c2533trr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trr.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145739315950) c2533trl c2533trr (by decide +kernel) c2533trl_closed c2533trr_closed
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694973712877) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 9090351217
noncomputable def c2534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f333c3f233cbcf2f00fc3d0cf40f100c303130f7c32
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2534t⟩
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  decide +kernel
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 9154351217
noncomputable def c2535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0cb33d3cf7f3d30f7c3d00c00f1c3c433d
noncomputable def c2535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03f03cccf3fcbff2f3c83f2cfc8c03
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2535t⟩
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tl.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tr.values = true := by
  decide +kernel
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 9218351217
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cb33d3cf7f3d30f7c3d00c00f1c3c433d
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03f03cccfffc80030fcb3f23fcb003
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 9346351337
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccf0fcbc3233cbc03f0f40f130f4c0c00c000cf03033d
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 9346351357
noncomputable def c2538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff00fc0f33c8c32f0c83f2f0f403d30f7c0c00c0c0c03c433d
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2538t⟩
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  decide +kernel
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 9346351397
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00f4c3df0f403100c0c0cf0300f1
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf003cc0ff03c3f2f0c80f233cbc03
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 9346351537
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d03c4ffcfff03f1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc03f03fccf3fcbcf20fcbc323cf7f3d33cbff2
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 9346351597
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fcf4c320cf4c3df0f4f3d03c7f3c0cc7c3c00c0c3c3cf003d
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3cc0ff03ff0ffc0c3f2f00ccf2fcc80f2f3cbcc3
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 9509551217
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc03f03cc3e33c83f2f0fbcfd0cf4cfd30f4030f0c00f1f0f7c32
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 9538351217
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccff00ccf20fc8c0f30cbc3d0cf403d00c00f130f7c32
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 9672751217
noncomputable def c2544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d0cf40f100c3c30c0c4c3d
noncomputable def c2544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33f03c3f2f0c8cf2f3cbc0e
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2544t⟩
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  decide +kernel
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 9675951217
noncomputable def c2545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdc0cbf3dccf4f3d33f4c3df0f40f100c3c30c3c433d
noncomputable def c2545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33f03cff2ffc83f233cbcf2cfcbc0e
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2545t⟩
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tl.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tr.values = true := by
  decide +kernel
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 9679151217
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdfcf733d3cf40fdf0f70f130f7c3000c0c3003c433d
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0cfc0ec0cfc0fffcb3f23fcbcf2f0c8cf20fc8c0e
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 9688751217
noncomputable def c2547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff0cfc0f0fcbc3233cbc0e33f7c3d0cf40f100c3c3030f7cfd
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2547t⟩
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  decide +kernel
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 9691951217
noncomputable def c2548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320cf4cfdf3f4c3d00c3c3003c7c3d
noncomputable def c2548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30cfc33f03cc0e33c83f2003bc0e
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2548t⟩
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tl.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tr.values = true := by
  decide +kernel
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 9695151217
noncomputable def c2549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f433d33f403d00c3c3003c4c3d
noncomputable def c2549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ff03fc0ef0c8cf20fcbc33
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2549t⟩
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549tl.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549tr.values = true := by
  decide +kernel
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 9701551217
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff0cfc0f0fcbc3233cbc3e33f7c3d0cf40f100c3c3030f7cfd
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 9704751217
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f433d33f40f100c3c30f0c4c3d
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33f03ccfe33c83f2f0fbcfe
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 9707951217
noncomputable def c2552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff0cfc0f0fcbc3233cbc3e33f7c3d0cf40f100c3c3030f7cfd
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2552t⟩
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  decide +kernel
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 9711151217
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff0cfc0f0fcbc3233cbc3e33f7c3d0cf40f100c3c3030f7cfd
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 9720751217
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff0cfc0f0fcbc3233cbc3e33f7c3d0cf40f100c3c3030f7cfd
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 9723951217
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2f0c8cfdf3f4cf23cf7c3d0cf40f100c3c3030f7f3d
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff0cfc0ff33c3fe3ff8cfeffcbc3ef3fbffe
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 9727151217
noncomputable def c2556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cf4f3dfcf4c3d00c3c3003c7c3d
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333c3f2f0c8cf2f3cbc3e
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2556t⟩
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tl.values = true := by
  decide +kernel
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 9794351217
noncomputable def c2557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f333ccf20fcbc33f0f433d00c00f130f7c32
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2557t⟩
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  decide +kernel
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 9986351237
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d3cf4c3df0f433df3300f100c300c33330f1
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff2f0cfc0f0fcb3f2f0c8cf2f3c8ff2
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 9986351257
noncomputable def c2559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df0f433dccf70f1c0f7ccc00c0ccc03c4c3d
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff2f0cfc0f0fcb3f2f0c8cf2f3c8ff2
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2559t⟩
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tl.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 9986351337
noncomputable def c2560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330f0cfc33c0c00c000c303030c
noncomputable def c2560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3d3f33fcc03c7c3d
noncomputable def c2560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2560tll c2560tlr
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0fffcfc0f333ff33ffcbc330fcbf3233cbcf23fcbcf3
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2560t⟩
theorem c2560tll_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tll.values = true := by
  decide +kernel
theorem c2560tlr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tlr.values = true := by
  decide +kernel
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2560tll c2560tlr (by decide +kernel) c2560tll_closed c2560tlr_closed
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 9986351357
noncomputable def c2561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc33f03fcf2f0c8cf20fc8f3df0f433d03c40303333ccc30f7f3d
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2561t⟩
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  decide +kernel
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 9986351397
noncomputable def c2562tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c40f100f4fcc00c0cccf333fcc
noncomputable def c2562tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f32fcc8c320cf4f3dfcf7c32
noncomputable def c2562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2562tll c2562tlr
noncomputable def c2562trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfff2f3c83f23fcbc33
noncomputable def c2562trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2562trl c2562trr
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2562t⟩
theorem c2562tll_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tll.values = true := by
  decide +kernel
theorem c2562tlr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tlr.values = true := by
  decide +kernel
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2562tll c2562tlr (by decide +kernel) c2562tll_closed c2562tlr_closed
theorem c2562trl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562trl.values = true := by
  decide +kernel
theorem c2562trr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562trr.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2562trl c2562trr (by decide +kernel) c2562trl_closed c2562trr_closed
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 9986351457
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f333c3f2f0c8cf2f0ccc3df0f7cfc00c0cfc03c433d
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 9986351537
noncomputable def c2564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3d03c43f1f0f43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c2564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cff2ffcbcf2f0c8cf20fcbc33
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2564t⟩
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tl.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tr.values = true := by
  decide +kernel
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 9986351597
noncomputable def c2565tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0cc40f100f4ffc00c0cfcf3f3ffc
noncomputable def c2565tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f32fcc8c320cf4f3dfcf7c32
noncomputable def c2565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2565tll c2565tlr
noncomputable def c2565trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfff2f3c83f23fcbc33
noncomputable def c2565trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff03cf0ffc3fccf
noncomputable def c2565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2565trl c2565trr
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565tll_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tll.values = true := by
  decide +kernel
theorem c2565tlr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tlr.values = true := by
  decide +kernel
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2565tll c2565tlr (by decide +kernel) c2565tll_closed c2565tlr_closed
theorem c2565trl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565trl.values = true := by
  decide +kernel
theorem c2565trr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565trr.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2565trl c2565trr (by decide +kernel) c2565trl_closed c2565trr_closed
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 10085551217
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff0cfc0f0fcbc3233cbc3e33f7c3d0cf40f100c3c3030f7cfd
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 10178351217
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf0fc8cf2f3cbc33fcf433d3cf4c3d00c00f1f0f7c32
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 9026359237
noncomputable def c2568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcc3333fff2cfc8ff2330ff3dccf4f3dc3c4030c0300f10cf43f2
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2568t⟩
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  decide +kernel
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 9026359297
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf733d3cf70f100c300c03c433d
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcc3333c003cfc8ff2ffc8cc3
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 9026359537
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff43f2330c0f100c0cf0c0f033d
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 9026359597
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8cc303c4030c0f033d
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 9157559217
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcc3333f00e3fcbff2330c3f23cf7f3d0cf403003c70f1ccf73f2
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 9173559217
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdfcf40fdccf7c3d0cf4f3dc0f70f100f7c3000c0c3003c4c3d
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff30fc03330cc0fc038ff2ffc83f2f3f7032cfc8c03
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 9189559217
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdccf4f3dfcf403dc0f40f100c0c30c3c433d
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccc3f30cc0fffcb03e0fcb3f23fc8c03
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 9205559217
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb03e330c33d00c0cf003c43fd
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 9237559217
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f333c0ce330f00f03c433d00c033030c43f2
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 9269559217
noncomputable def c2577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f10cf4f3100c03f030c40f1
noncomputable def c2577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccfcf3f30f330cfc3c03f0cf
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2577t⟩
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  decide +kernel
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 9666359277
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf4cfd0cf733d3cf70f130f7c0c00c3c3003c7c3d
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf33cfcf3f03fff230cf3f2c0c83f23fcbc33
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 9666359297
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd3cf7f3d0cf4c3df0f733d00f40f1c3c7c3000c0c30f03303d
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff3cfc3333ccc0fc0ccff2ffc83f233f7cfdcfc8c33
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 9666359337
noncomputable def c2580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cf43f233cfc0c00c000c30300f1
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2580t⟩
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  decide +kernel
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 9666359397
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f40f100c3c30f03003d
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ff03fc33f3f43f230cccf3
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 9666359477
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33cfc0f0fcbcfdf0cbc330cf4c3df0f7c3c00c3c3003c4cfd
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 9666359537
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333c3f20fc433d33cfffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 9666359597
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8cf303c4030f0f033d
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 9829559217
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33cfc0ff0fbc320fcbc3333f7c3d0cf40f100c3c3030f7cfd
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 9026399437
noncomputable def c2586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c2586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2586tll c2586tlr
noncomputable def c2586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd03cbcfd0ff4ffdfcf40fd00f433d3cf4cfd
noncomputable def c2586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3c3c0cf030c3c3303cccf
noncomputable def c2586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2586trl c2586trr
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586tll_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tll.values = true := by
  decide +kernel
theorem c2586tlr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tlr.values = true := by
  decide +kernel
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2586tll c2586tlr (by decide +kernel) c2586tll_closed c2586tlr_closed
theorem c2586trl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586trl.values = true := by
  decide +kernel
theorem c2586trr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586trr.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2586trl c2586trr (by decide +kernel) c2586trl_closed c2586trr_closed
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 9157599217
noncomputable def c2587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30e0fc800e030c0f10fc40f000c03300fc033d
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2587t⟩
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  decide +kernel
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 9666399257
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3dc3c403d30f4331ccc4f0c00c0c0cc0c40f1
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cf0ffc3c0cf03ccc0f33c83f23fcbc0f
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 9666399437
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c0cc40f1f3c3ff000c3c30fcc0c3c
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cf0f333c3cf0fc80f333f4ffd03c8c0f
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 9666399477
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c03f2033cff00f3c0f4033d000c0333c003c4f0f2
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 9666399497
noncomputable def c2591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cf4f3dfcf4c3d0cc40f100f7c3d
noncomputable def c2591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2591tll c2591tlr
noncomputable def c2591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3cc3f23ff7ffd03cbc33
noncomputable def c2591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cff03cf0ffc3cccf
noncomputable def c2591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2591trl c2591trr
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2591t⟩
theorem c2591tll_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tll.values = true := by
  decide +kernel
theorem c2591tlr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tlr.values = true := by
  decide +kernel
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2591tll c2591tlr (by decide +kernel) c2591tll_closed c2591tlr_closed
theorem c2591trl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591trl.values = true := by
  decide +kernel
theorem c2591trr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591trr.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2591trl c2591trr (by decide +kernel) c2591trl_closed c2591trr_closed
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 9829599217
noncomputable def c2592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f100f433df3c3ff000c3c30fcc0331
noncomputable def c2592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cf0f333c3cf3cf80f303c83f230f8c0f
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2592t⟩
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tl.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tr.values = true := by
  decide +kernel
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 10315847217
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf0f3830e0338c030fc803203c80f100c303033c400e
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 10379847217
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80f2c3c8cf2c3c403200c303103c7032
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03303fc0f0c3b30e003b00e3038f0e
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 10955863217
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8ccd00c80f203c70f100c3c3000c700d
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf0c3b30e3fc800ec038f0e
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 10955871217
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2c3c4ccd00c3c3003c4032
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333f30e003b00e0c38f0e
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 10955879217
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230c8ccd00c3c3003c7ccd
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00f303cc330fc800e0c3bc33
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 10955903217
noncomputable def c2598tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14e806fd45a53a01bf5140000003281053a000f49694e8003d25a76201bdfa29d88def7e8000000006029d48000180a762000dfa29d8bdef7e8
noncomputable def c2598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa0dfa975052837ea5d400a3f52bd1002801ea5d414a007a97500003d4af4400a0f52bd1a53a37bf51414ebdefd45a53af7bf5140003f52bd1
noncomputable def c2598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89806273861) c2598tll c2598tlr
noncomputable def c2598trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6a57cd20001a93299800a0003eb200283d4bac800a3f52eb2000001b28780006a4ca1e0528f7ea5d400000653820001a95ce0814a0000eaa
noncomputable def c2598trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x32fd4997c0038f5265f00323d4997c003bf5265f053a01ea32c14e8dfa8cba53a000120c14e800050f000e000d85c14ebdfa8cb
noncomputable def c2598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2684398198) c2598trl c2598trr
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2749344117) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1efd0dfa00f4fd487a93def1bde01bc0018000), (unpackWindows 5 3 5 0x529d053a0a5000a0000), c2598t⟩
theorem c2598tll_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tll.values = true := by
  decide +kernel
theorem c2598tlr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tlr.values = true := by
  decide +kernel
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89806273861) c2598tll c2598tlr (by decide +kernel) c2598tll_closed c2598tlr_closed
theorem c2598trl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598trl.values = true := by
  decide +kernel
theorem c2598trr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598trr.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2684398198) c2598trl c2598trr (by decide +kernel) c2598trl_closed c2598trr_closed
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2749344117) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 10955911217
noncomputable def c2599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf003830e30cc03203c80f100c3c3033343f2
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2599t⟩
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  decide +kernel
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 10955919217
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32030c830cd0cf343fcd3cfc0fff0000c0f0303c3c000f1
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c300f00c3c0f0f0c0cc333300fc8000e00c383f33
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 10955943217
noncomputable def c2601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3f4032c3cb0f1f0f7c3100c3c3003c4cfd
noncomputable def c2601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc33333bcce303f30e3c3b00effc800e0c3bf0e
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2601t⟩
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tl.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tr.values = true := by
  decide +kernel
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 10955951217
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c0c80f2c3c8cfdf3f40f100c3c30c3c4032
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffc38c33303c30ecc3b00effc800ef038f0e
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 10955959217
noncomputable def c2603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb03203cb0f2c3c4cfd00c3c3003c4032
noncomputable def c2603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f0c3b30e003b00e3038f0e
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2603t⟩
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tl.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tr.values = true := by
  decide +kernel
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 10955983217
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0c383f20038c3300c8cfd0ff40f100c3c300fc40f2
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 10955991217
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf0f3830e0338c330fc803203c80f100c3c3033f400e
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 11019847217
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f20fcb3f2c3c403200c3c3103c40f2
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333cf0ec03830ecc38cce
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 10319047257
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0c38003030c0f20fc803100c000c03c400e
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 10319047457
noncomputable def c2608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f20cc8032c0cb332c3c4c3103c403c00c3030c0f0cf1
noncomputable def c2608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf003f0c3330c0cf300c3cecf380cecc38f0ec3380c3
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2608t⟩
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  decide +kernel
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 10383055217
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0c380c3003403003c43f2
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 10959047237
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbcf10cc8f32f0300f100c30303030cf1
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fcf3033f0cfff380f30c383ce3f38cf3
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 10959047337
noncomputable def c2611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30e03cc0f100c000c30303f2
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2611t⟩
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  decide +kernel
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 10959047537
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0c383f10fc80f33ff0cfc0ff0c3c00c03f003f00f1
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 10959047597
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf333c30e03cccf303c433200c0c3cf0f03f2
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 11023055217
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbc0d0cc8f3233c7cf100c303003c4c0d
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fcf3033f0cfff380f30c383ce3f38cf3
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 10395847217
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff200c8cf20fc80f100c3031ccc70f1
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333cc03303830e3c38f03
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 10971863217
noncomputable def c2616tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0340f1c3c400df3c003100c3c30fcc0331
noncomputable def c2616tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8032c0c8c32f334fcdcc370cd3337fcd
noncomputable def c2616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2616tll c2616tlr
noncomputable def c2616trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3b00e303bc0e3fcbff2c3c83f2cfc800e
noncomputable def c2616trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0f3c3cccff0ccf333c3bf0e30cff33
noncomputable def c2616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2616trl c2616trr
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2616t⟩
theorem c2616tll_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tll.values = true := by
  decide +kernel
theorem c2616tlr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tlr.values = true := by
  decide +kernel
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2616tll c2616tlr (by decide +kernel) c2616tll_closed c2616tlr_closed
theorem c2616trl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616trl.values = true := by
  decide +kernel
theorem c2616trr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616trr.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2616trl c2616trr (by decide +kernel) c2616trl_closed c2616trr_closed
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 10971903217
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0c38c3303c83f20038f33
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 10971911217
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3cccccf0c380320fc8c333337ff003c7f3000c3c30f3c0fcd
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 10971919217
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333cc330fc830e3cccfcd03c4ccdf3c0030f0c3f30ffc0032
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 10971943217
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff7f3dffc7c3d33f40f1f0c7f31f3c0030f0c3f30ffc3cf1
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3cccccfff3bcce3f38c33fc3830e3c38c0e0fc800ef038cce
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 10971951217
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f4ffd00cbcf000c3c30fcc00f1
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff338c333cccf0e303bc0e0c3bf0e
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 10971959217
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f4ffd00cbcf000c3c30fcc00f1
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333cc33303830e3c38f33
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 10971983217
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc7cf000c3c30fcc3ff0
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf33333c30e3ff40320fc8c33
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 11035847217
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3cccccf3f3830e3338c3300cbcf1ffc7f3100c3c3103c43f2
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 10975143217
noncomputable def c2625tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff0f0c7f313cc3f3000c0c30f0c3cf0
noncomputable def c2625tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffd3cf7f3dffc4c3df0f40fd
noncomputable def c2625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2625tll c2625tlr
noncomputable def c2625trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcce3f3bfcef03830e0fc800e3038cce
noncomputable def c2625trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3c3ff0f333fc0f3ccc00f303c30f
noncomputable def c2625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2625trl c2625trr
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2625t⟩
theorem c2625tll_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tll.values = true := by
  decide +kernel
theorem c2625tlr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tlr.values = true := by
  decide +kernel
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2625tll c2625tlr (by decide +kernel) c2625tll_closed c2625tlr_closed
theorem c2625trl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625trl.values = true := by
  decide +kernel
theorem c2625trr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625trr.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2625trl c2625trr (by decide +kernel) c2625trl_closed c2625trr_closed
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 10975151217
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20038ffd03f4cfd00cbf30f3c3c3000c0c303cc00f1
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccf3ccc00f303fcce00ccf0ef03830efc38c33
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 10277471257
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cdc3370f10334ccdc0c7cf03033c3000c0c3033c00f1
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc3f8f3e03fbc0f0cfb03e30f8ff20fcb3f200fb33e
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 10277471457
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe333c0fe0fc833e33fbc3103c4c3c00c0cf0f0f03cd
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 10469479217
noncomputable def c2629tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337cf000c0c3033c00f1
noncomputable def c2629tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8032cf34fcdff37032
noncomputable def c2629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2629tll c2629tlr
noncomputable def c2629trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf833eccfbff20fcb3f23fcb03e
noncomputable def c2629trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333c00f300ccc3f30c0cf
noncomputable def c2629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2629trl c2629trr
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2629t⟩
theorem c2629tll_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tll.values = true := by
  decide +kernel
theorem c2629tlr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tlr.values = true := by
  decide +kernel
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2629tll c2629tlr (by decide +kernel) c2629tll_closed c2629tlr_closed
theorem c2629trl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629trl.values = true := by
  decide +kernel
theorem c2629trr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629trr.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2629trl c2629trr (by decide +kernel) c2629trl_closed c2629trr_closed
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 11109479217
noncomputable def c2630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3343cd30c80f100c3c3033c0ccd
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00f033fc330fcbc3e0cf8cf3
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2630t⟩
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 11045511217
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340f1f034ccdf3c0ff000c3c3033c3ff0
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccf33fccccf30f833eff343320fc8f3e
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 10469519217
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0cf83f200f83030f340f10334cf000c0c303fc00f2
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 11109519217
noncomputable def c2633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf00f3c0fcf03c3c3ff300c3c3f0f00fcc0f330fccc3f030000c0f0300ccc0ff30
noncomputable def c2633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3c803f23c3c80c320c3c83cf20cf34fccd00f340ccd0c334f0cd0f334f3cd
noncomputable def c2633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2633tll c2633tlr
noncomputable def c2633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcccf00f0ccccf33e00ccc0f3300cf83c3e3f0f8f03e3cfc8303e030f8333e
noncomputable def c2633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccffc33c30cf3c33c3ccf3fc3c0f0f0fc3cf30f00c3c330ffcc3fff0f
noncomputable def c2633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c2633trl c2633trr
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2633t⟩
theorem c2633tll_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tll.values = true := by
  decide +kernel
theorem c2633tlr_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tlr.values = true := by
  decide +kernel
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2633tll c2633tlr (by decide +kernel) c2633tll_closed c2633tlr_closed
theorem c2633trl_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633trl.values = true := by
  decide +kernel
theorem c2633trr_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633trr.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c2633trl c2633trr (by decide +kernel) c2633trl_closed c2633trr_closed
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 10277543397
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40f130f7c3d33c3c0c00c0c30f0c3c31
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f333ccfef3f8c0f30fbc3e0ff43f200f833e
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 10277543597
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfdf0f3c3100c0cf0f3c00f1
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33fbcfe333cf3efff43f20cfbf3e
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 10277551257
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c4cfdf3f7c0c00c3c3033c3031
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccfef03fc3ef3c83f230f833e
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 10277551397
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c40fd33f4cf000c0c30f0c3c0c
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33f8c0ff03fc3e0fc803e30f833e
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 10277551457
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe333c3f20cf8cfef0c40f100c0cf0f0f03fd
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 10277551597
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc833e33f80f100c0cf0f0f03fd
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 11045599217
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff40f100c0cf03fc3c3d
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccccf0f3ccf30cc83f20cf83f3
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 10344671217
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c0c8ccdf3343f2f3c70f133c4c3100c303003c4c0d
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffffb3fe3ff8c03c3fbf3e03fb33ec0f833e3cf83fe
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 10984671217
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c0c8ccdf3343f2f3c70f133c4c3100c3c3003c4c0d
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffffb3fe3ff8c33c3fbf3e03fb33ec0f833e3cf83fe
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 10344679217
noncomputable def c2643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf334cf100c303003c7cf1
noncomputable def c2643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc03c03cffe0fc833e0ffbffe
noncomputable def c2643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2643tl c2643tr
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2643t⟩
theorem c2643tl_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643tl.values = true := by
  decide +kernel
theorem c2643tr_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643tr.values = true := by
  decide +kernel
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2643tl c2643tr (by decide +kernel) c2643tl_closed c2643tr_closed
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 10984679217
noncomputable def c2644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03cccf0ff83f20cfbc3330c8ccdf3340f100c3c3033c7c32
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2644t⟩
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  decide +kernel
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 10344719217
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf13fc70f000c3030ccc33f0
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3c0c30f333c3fe00c83f20cf8c03
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 10984719217
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf13fc7cf000c3c30fcc3ff0
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ccc30f333c3fe00c83f20cf8c33
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 10280735397
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf0ff8c0f0cf83f200f80fe30f40f133c7c0c00c3c3030c4cfd
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 10280735597
noncomputable def c2648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc833e0ff8cf100c3c3c03c4cfd
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2648t⟩
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  decide +kernel
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 10344751217
noncomputable def c2649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c2649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf3ffbffef00fcfef0f833e33f83fe
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2649t⟩
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tl.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tr.values = true := by
  decide +kernel
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 10984751217
noncomputable def c2650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c3c30f0c4cf1
noncomputable def c2650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3fef0cccfe0fcbc3e0cfbcfe
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2650t⟩
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  decide +kernel
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 10344759217
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fffef00fc0ff3f83fef0f833e33f8ffe
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 10984759217
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4cfdf3f40f100c3c30f0c4cf1
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33f03fcfef0f833e33f83fe
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 10347847217
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef0c8cf20fc8cf100c303003c7cf1
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffffbc03f03c3fe0cf8cfef3f8ffe
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 10411847217
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f333c33e30fbc3ef00ccf2f3c80f100c3031f0c83f2
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 10667847337
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccf0cf8c3ef0fbc0333c80f1f0c8c0c00c000cf0303f2
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 10667847397
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8c32f0c8cf2f0300f100c000c3030032
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c00f303fc0f000cc0330fbc3e0cfbc03
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 10667847537
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8cf203c4ffcfff03f1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc03f03fccf3cfbc3e0cfbff20fc8ff230fbf3e
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 10667847597
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2fccbc320cc8cf2fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3fcc3f03c0cf030fc03fc0cf3ef0f833efcf8cc3
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 10987863217
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203c8c32f0cb0f233370f1c03403100c3c3003c7ccd
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff0ccf3efcf8c0f0cf8c3ef0f803e3fcbff2c0fb33e
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 10987871217
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f0c8cf2f3c8ccdf3340f100c3c30c3c4c32
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffcfbc33f03c33eccf8c3effcb03ef0f8f3e
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 10987879217
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00ff03c33e30fbc3ef0cccf230cbc323334030f0c00f1f3343f2
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 10987903217
noncomputable def c2662tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x576000f096b5d8003c250000000ca04000625628100012b58a06bb8e1f87c8aee23c49f62bb880787c800000000602bb48000180aee327e1f22bb8bf127d8
noncomputable def c2662tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6256b55002a01e25b400a8f12b550000fc4ad5400abf12b550576fc3f116b5dbf0fc45ad77893f11415d8f0fc45ad763c3f1140000f12b55
noncomputable def c2662tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93921279045) c2662tll c2662tlr
noncomputable def c2662trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5acca9e056a00036a80005ac5382000001b2a780004acca9e056b87e25b40000065382002b27e25b415ac9f896d002b87e25b40004ac5382
noncomputable def c2662trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15dbf128db0577895a36c003e256617000f2b5985c15d8f128dbad76000120c15d800050f002b895b6c800acad6db2002a002abb80038003617
noncomputable def c2662tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818588082) c2662trl c2662trr
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93013379437) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc3f127e003c4ad6c4acfc487893f0f1e1f893c0018000), (unpackWindows 5 3 5 0x56bb05760ad400a8000), c2662t⟩
theorem c2662tll_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tll.values = true := by
  decide +kernel
theorem c2662tlr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tlr.values = true := by
  decide +kernel
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93921279045) c2662tll c2662tlr (by decide +kernel) c2662tll_closed c2662tlr_closed
theorem c2662trl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662trl.values = true := by
  decide +kernel
theorem c2662trr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662trr.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818588082) c2662trl c2662trr (by decide +kernel) c2662trl_closed c2662trr_closed
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93013379437) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 10987911217
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ccd00c3c3003c7ccd
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33f03cf3e30fbc3e0cfbf3e
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 10987943217
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33f03ccfe30fbc3e0cfbcfe
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 10987951217
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccf0cf8c3ef0fbc3333cbcfdf0c80f100c3c3033f43f2
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 10987959217
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccf0cf8c3ef0fbc3333cbcfdf0c80f100c3c3033f43f2
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 10987983217
noncomputable def c2667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc323ff7ffd33c8cfdf3f40f100c3c300fc43fd
noncomputable def c2667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cf3efcfbc3effc8c3e0cfbc33
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  decide +kernel
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 10987991217
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef0c8cf20fc8cfd00c3c3003c7cfd
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffffbc33f03c3fe0cf8cfef3f8ffe
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 10987999217
noncomputable def c2669tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8f032fc0c8f0fd000c3f030003c7f0fd
noncomputable def c2669tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f8303e3c0f8f3f2fc3c803f20cfcbf3f2
noncomputable def c2669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2669tll c2669tlr
noncomputable def c2669tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3c33cf3cf3cf0cffc03c30cffc33ff0333fcfbff3e03cf8333e3ccfbf33e0fcf8f00f
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2669t⟩
theorem c2669tll_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tll.values = true := by
  decide +kernel
theorem c2669tlr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tlr.values = true := by
  decide +kernel
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2669tll c2669tlr (by decide +kernel) c2669tll_closed c2669tlr_closed
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tr.values = true := by
  decide +kernel
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 11051847217
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccff3f833e33fbc3330f8cf20fc80f100c3c31f0cbc3e
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 11307847337
noncomputable def c2671tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330f0cfc33c0c00c000c303030c
noncomputable def c2671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbc323f33fcc03c7f32
noncomputable def c2671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2671tll c2671tlr
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0fffcfc0f333ff33fcfbc330cfbff230fbc3e3cfbcf3
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2671t⟩
theorem c2671tll_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tll.values = true := by
  decide +kernel
theorem c2671tlr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tlr.values = true := by
  decide +kernel
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2671tll c2671tlr (by decide +kernel) c2671tll_closed c2671tlr_closed
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 11307847397
noncomputable def c2672tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbfcc03c43f13333ccc00c00f00330fcc
noncomputable def c2672tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0fc8ff2ffc8cf2f0c8f32fccbcf2
noncomputable def c2672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2672tll c2672tlr
noncomputable def c2672trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccff3ef0f833e3cf8c33
noncomputable def c2672trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fffcfc0f0c3ff0f
noncomputable def c2672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2672trl c2672trr
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tll_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tll.values = true := by
  decide +kernel
theorem c2672tlr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tlr.values = true := by
  decide +kernel
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2672tll c2672tlr (by decide +kernel) c2672tll_closed c2672tlr_closed
theorem c2672trl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672trl.values = true := by
  decide +kernel
theorem c2672trr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672trr.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2672trl c2672trr (by decide +kernel) c2672trl_closed c2672trr_closed
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 11307847537
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc3203c43f133c83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cf3efcfbc3effc8c3e0cfbc33
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 11307847597
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff2f3c833233c83f20fc43fc03c4cfc00c03f0f3f3c32
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf0fcfc3333ccf3ef0f833efcf8ff3
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 10351047257
noncomputable def c2675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e3fcbff20fc80f2c3cb3f233c40f1c3c700c00c303000c7cf1
noncomputable def c2675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30cc03330cc0f3ff83fecff8f3e0cfb33efcfbffe
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2675t⟩
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tl.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tr.values = true := by
  decide +kernel
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 10351047457
noncomputable def c2676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e00fb03e3fc83f2cfcbff233c40f1c3c703c00c303030c7cf1
noncomputable def c2676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30cc03330cc0f3ff83fecff80fe3cfbf3ec3fbffe
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2676t⟩
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tl.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tr.values = true := by
  decide +kernel
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 10415055217
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcc3333ff3eccf8f3e330fff2cfc8ff2c03403003c70f10fc833e
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 10415095217
noncomputable def c2678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333c0cd0fc833e03c700d00c0c300cc330d
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2678t⟩
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  decide +kernel
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 10415175217
noncomputable def c2679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cfc3333c33ecff43f2330f0fd0fc703d3fc003033c03f003c43fd
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2679t⟩
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  decide +kernel
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 10991047237
noncomputable def c2680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfbcf10fc80f100c3030f030cf1
noncomputable def c2680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fffefcf83fe3ff8cf3
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2680t⟩
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  decide +kernel
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 10991047337
noncomputable def c2681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc833e33cfc0c00c000c30300f1
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2681t⟩
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  decide +kernel
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 10991047537
noncomputable def c2682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333c33e0fc43f233cfffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2682t⟩
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  decide +kernel
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 10991047597
noncomputable def c2683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cf8cf303c4030f0f03f2
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2683t⟩
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  decide +kernel
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 11055055217
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfbc0d0fc8cf100c303003c7cf1
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fffefcf83fe3ff8cf3
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 10367047257
noncomputable def c2685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3cccf030c03e0cf8c0f03c833103c430c00c000c00c43f2
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2685t⟩
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  decide +kernel
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 10431055217
noncomputable def c2686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c33e0c343f2030c0f10fc40f000c03300fc000d
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2686t⟩
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  decide +kernel
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 11007047237
noncomputable def c2687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c2687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1f3c70f133c43f1ff333cc3f33cccc330ccc0f300f1
noncomputable def c2687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2687tll c2687tlr
noncomputable def c2687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffecff8ffefcfb33e3cf83feffcb3f23fcbf32ccc8f320fc833e
noncomputable def c2687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfffcf3f33fcfcf3c3cccf30fcc0cf
noncomputable def c2687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2687trl c2687trr
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2687t⟩
theorem c2687tll_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tll.values = true := by
  decide +kernel
theorem c2687tlr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tlr.values = true := by
  decide +kernel
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2687tll c2687tlr (by decide +kernel) c2687tll_closed c2687tlr_closed
theorem c2687trl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687trl.values = true := by
  decide +kernel
theorem c2687trr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687trr.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2687trl c2687trr (by decide +kernel) c2687trl_closed c2687trr_closed
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 11007047257
noncomputable def c2688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fc833203c70f133cbf0cc0c7c0c00c0c0c3c33331
noncomputable def c2688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f33cfc0f033cf3efcfbc3effc8c3e0cf80f3
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2688t⟩
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tl.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tr.values = true := by
  decide +kernel
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 11007047477
noncomputable def c2689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c033e033cff00f3c3c803f2000c0333c003c4f03e
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2689t⟩
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689t.values = true := by
  decide +kernel
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 11007047597
noncomputable def c2690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f30fc833e33cff3c03c7c3c00c0c3c3cf0332
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2690t⟩
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  decide +kernel
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
