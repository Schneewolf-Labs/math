import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1003M : Machine 4 := unpackMachine4 713535277
noncomputable def c1003tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3033ccccf30f00c000c030300c033f00c
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc8c032f00c800fd003c700f1c00f700fd
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1003tll c1003tlr
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff0f3cc3ccf0f3f0338c3f2f0fc8c0ce0c3cc0ff3
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1003t⟩
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tll.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlr.values = true := by
  decide +kernel
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 713543277
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fcb003dc03c4003d00fcbf3cc0c0c733cc000c033cc3cf3000f1
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccc0ce0033b00cef0338cff3
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 713575277
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc7003d003c433f103fc4cff00cf30c3f0000c0c0f003fc03fcc
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfce03fccc0ce30f380fcec3ff403f200ff703fd03ff40ff2
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 713591277
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfccc0ce00fcbc00e0cfccc0f2003c7003d0cf3000303c333f0ccc00c7c0f2
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 713599277
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c800f1c00f7f00c000c3300c3c03033cc
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccf0f3fc3cc30f300fc8c0ce303cf30f3
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 1999847277
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcb00f100fcb03f23cf33f3cc000c033ccccf3000f1
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003f3ff33ffcffff333fcfcff3f03380ff3c3fcc3ff3
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 4559847277
noncomputable def c1009tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33f00c000c0300c3c03033cc
noncomputable def c1009tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcb03f230fcbc032c03c40032300c803f2
noncomputable def c1009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1009tll c1009tlr
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003cfff3fffcc3ff333fcfcff3cffcc0ff33c3cff0f30c3cfc0ce003cf00f3cc3cf0ff3
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1009t⟩
theorem c1009tll_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tll.values = true := by
  decide +kernel
theorem c1009tlr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tlr.values = true := by
  decide +kernel
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1009tll c1009tlr (by decide +kernel) c1009tll_closed c1009tlr_closed
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 8399847277
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2003c430f1033c40330000c0c030330c033cc
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f030f0033f000f3333803ce03fcf0c0f
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 10959847277
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcf000f3c3ccc0ce0c3cff0f3f00c800f1300cbf00c000c0f00c0cf3003f2
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 16079847277
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f20033b03f2c03c403f230fcbf3cc0c0c733cc000c033cc3cf3000f1
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003fcffccfff3fffcccff3f3fcc0ff33033bc0cec3fcc3ff3
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 21199847277
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc403f2003c433f103fc4cff00cf30c3f0000c0c0f003fc03fcc
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffc3fff00ff00fff03ff33f380ff330338c3ce03f3b003f
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 22479847277
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc80ff133fc403f2003c4c0f1000c033cc0ff30c3f1
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff00ffc0ffc0fff33f380ff30ffc8c0ce30f3b003f
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 25039847277
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c800f1300cbf00c000c3300c3c03033cc
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fff0f303fcf30f330338c0f30c3ccf0f3
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 726255277
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd0333433cc00c3030cc003c4300c3c0303330000c0303000033f00c
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c3ccf0f3fc3ccc00e3033800f2300cbc03200fc800f3
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 726263277
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c433103c4ccc00c0c303cc0fcc
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc3b0cecf383f20c340cd03cb00e
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 726271277
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3ce0c3800ec03b30e0334fcc03c4f3000c0c3033303f2
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 726295277
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf383f3cc383f2c03b0ce03c4ccc3f3033000c0c303cc00cd
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 726303277
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3cec0380f20fcb30e03c4fcc0cc4f3000c0c3033300cd
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 726311277
noncomputable def c1021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0cf030f3000c0c30f0c3f30
noncomputable def c1021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320334ccdf337fcc3333ccc3f300f1
noncomputable def c1021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1021tll c1021tlr
noncomputable def c1021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ec03830ecc383f20ccb332c3cb3f2
noncomputable def c1021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3c33b3ce03cfcf3
noncomputable def c1021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1021trl c1021trr
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021tll_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tll.values = true := by
  decide +kernel
theorem c1021tlr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tlr.values = true := by
  decide +kernel
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1021tll c1021tlr (by decide +kernel) c1021tll_closed c1021tlr_closed
theorem c1021trl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021trl.values = true := by
  decide +kernel
theorem c1021trr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021trr.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1021trl c1021trr (by decide +kernel) c1021trl_closed c1021trr_closed
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 726319277
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30cf000c0c303cc0ff0
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ce0ccf30e0f343f2c03b0ce
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 726335277
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdff300f1f333f0c3330fccf033f303033c3000c0c303cc0f0c
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333cf0cecf3bcf3c0383f2cfcb332f3f7032c3cb30e
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 726343277
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f10c30ccc00c0c303cc0fcc
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0fcf0ce333b3ce0fcb00e3cf40fd03cb30e
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 726351277
noncomputable def c1025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0cf030f3000c0c30f0c3f30
noncomputable def c1025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203f4cfdf3f7fcc3333ccc3f300f1
noncomputable def c1025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1025tll c1025tlr
noncomputable def c1025trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ec038c0ef0383f20ccb332c3cb3f2
noncomputable def c1025trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3fc3b0cecf38cf3
noncomputable def c1025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1025trl c1025trr
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1025t⟩
theorem c1025tll_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tll.values = true := by
  decide +kernel
theorem c1025tlr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tlr.values = true := by
  decide +kernel
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1025tll c1025tlr (by decide +kernel) c1025tll_closed c1025tlr_closed
theorem c1025trl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025trl.values = true := by
  decide +kernel
theorem c1025trr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025trr.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1025trl c1025trr (by decide +kernel) c1025trl_closed c1025trr_closed
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 726375277
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3cec0380fd0fcb30e03c4ccc3f30f3000c0c300fc03f1
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 726383277
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf383f3cc383f2c03b0ce0fc4fcc03c4f3000c0c3033300fd
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 726391277
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0fcf30e0fcb00ec338fcc03c4f3000c0c3033300fd
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 726399277
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0fcf30e0fcb00ec338fcc03c4f3000c0c3033300fd
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 729447277
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3cecc383f2c0380ce03c43313cc4fcc00c0ccc30c40f2
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 5852647277
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332003c4c032f00cbf00c000c0300c3c03033cc
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0ff300c3cf0f33033800f30c3cff0f3
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 8412647277
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cfc33b00ecc3b3ce3cc80f130c8ccc00c03303f303f2
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 9692647277
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcf383f3cc383f2c03b0ce3cc80f130c8fcc00c0ccc0cc40f2
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 18652647277
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f033fff0f330338f0f303fcfc0320ccc833cc000c3f00c003c403f2
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 21212647277
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf383f3cc383f2c03b0ce30c80f10fc4ccc00c03f03f30f32
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 22492647277
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ffc33b00ecc3b3ce3cc83f130c8fcc00c0ccc03c43f2
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 735863277
noncomputable def c1037tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c40031c00c4f3cc0cf3333ccfcf30f0cc0c33330cc3c3c000303c0c3f030fc3c3f0cc
noncomputable def c1037tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c800f2c03c8f3cd0cf3733cdfcf34f0cd0c33730cd30337000d30037c00df0337f0cd
noncomputable def c1037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1037tll c1037tlr
noncomputable def c1037trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccf33333cccff033cc0ccf0330cccfc0cef0038c0cef0fc803f2c0fc8c3f2300383033
noncomputable def c1037trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcfcf33f33cfcfc3f3c0fccc3f30cfcc0ff3
noncomputable def c1037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1037trl c1037trr
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1037t⟩
theorem c1037tll_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tll.values = true := by
  decide +kernel
theorem c1037tlr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlr.values = true := by
  decide +kernel
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1037tll c1037tlr (by decide +kernel) c1037tll_closed c1037tlr_closed
theorem c1037trl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trl.values = true := by
  decide +kernel
theorem c1037trr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trr.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1037trl c1037trr (by decide +kernel) c1037trl_closed c1037trr_closed
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 735895277
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3330fcc03c7ff000c3c30f3c030c
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333ccf0ce03c83f2c03b3ce
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 735903277
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34fcc00c40f1f3c3ff000c3c30fcc0ccc
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3ce30ccf33c03b30e3f340f20fcb0ce
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 735975277
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f133303cc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f3cf38c330ccc0cec3383f20ff4ffdc0383ce
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 735983277
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3f300f10fc7ff000c3c30f3c0ccc
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333ccf0ce3ff43f2c03b3ce
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 735991277
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc330cccf33c3383ce3ff43f2c03b3ce
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 742247277
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff33c3cff0f30c3cc03f2303fb30f3300c833cc003c4f00c000c3300cfc033c032
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 745455277
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc33730f1003c430f1cc034f00cfc030c00c000c0c030cc03033cc
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cc0ff30c3cf30f33c3cc03fe30ff803f2300cbc032303f8c0f3
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 745503277
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00dcc0c400f1000340031000c030cc0cf303031
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccc0fe00fccc03ecc03400f200fc800fe
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 745583277
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff433fdcc0f4c0fdcc3f433f103fc43fcc000c033cc003c43ff1
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffe03fccc0fe30ff80ffecfff403f203ff4cffd0fff40ff2
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 21228647277
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fc8f032003c700f100fc8f3cc0cf3333cc30f30003000f3303ccf0f33f3cc
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fffffcc30ffcffcfcff30ffccfff3c3fcfc0fe03fcf00fecc0f800fe303f8cff3
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 2031847277
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00cb30f1003c430f1c00c8f00cfc030c00c000c0c030cc03033cc
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cffc3cc0ff3cc03c30f3cc3ccc3fe303f803fe303ccf0f3
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 4591847277
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300ffc3cc0ff3cc3ccc0fe0c3ccf0f3f00c800f1300cbf00c000c0f00c0cf3003f2
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 8431847277
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320cf3000f1c00c8f00c000c0c00ccc033f00c
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300f3c3cff0f303fcc30f300fc8c0fe303cf30f3
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 16111847277
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03fcc0fcf03ffc3fb30fe3c3f80ff3303f800f100fc8f031000c033ccfc0c430fe
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 23791847277
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3303f303f80ff3003c400300cf3003f2
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 758255277
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccc0f30fcc0fc0ff000c00f033c00cc
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3f83fecffb03e0f343f200f80fe
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 758263277
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0fecff83f20f340f2c0f800d00c40f1333003033c0ff03f300cd
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 758271277
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fecff80fe0fcb03ec3f83f13f300f13fc003033c03f033303cd
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 758295277
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83f3ccf83f2c0fb0fe03c4ccc3f30cf000c03303fc03cd
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 758303277
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c3fb3fec0f80f20fcb33e03c4fcc0cc4ff000c0cf033303cd
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 758311277
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf3c0ff000c00f033c3ff0
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0fc43cd3f37fcc3333ccc3f300f1
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cf83f20ccb332c3cb3f2
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3fcfb0fecff8cf3
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 758319277
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330fcf0fe0fcb03ecff8fcc03c4ff000c0cf033303cd
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 758335277
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30fcb03ec3f8fcc03c4ff000c0cf033303fd
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 758343277
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc7c3df0c4fccff300f13330ff0ffc3cf000c0cf00fc03cc
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcfcfec3f8cfe0ff83f2c0f8ffdf3f43fdfff40fe
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 758351277
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10f30fcc03c4ff000c0cf00fc0ccc
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe3ffb0fe0fcb03e03f8cfe
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 758375277
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83f3c0f83fd0fcb0fe03c4ccc3f303f000c0cf03fc03f1
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 758383277
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf03e0ff43f2c3f8fcc03c4ff000c0cf033303f1
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 758391277
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30fcb03ec3f8fcc03c4ff000c0cf033303fd
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 758399277
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30fcb03ec3f8fcc03c4ff000c0cf033303fd
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 761447277
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf0fe0fcb03e0ff8cf10fc4fcc00c0ccc03c4ff1
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 8444647277
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cfc3fb03eccfb3fe0fc80f133c8ccc00c03303f30ff2
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 9724647277
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcff83f3ccf8ff2c0fb0fe33c80f103c8fcc00c0ccc0cc43f2
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 21244647277
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ffc3f8ff2c0fb3fe33c80f10fc4ccc00c03f03f303f2
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 22524647277
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fff0fe3fcb03ecff83f133c8fcc00c0ccc03c43f2
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 1987055297
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80cdc3340f13f33fccc3c43cc3333ccc033003030c000cc3333cc
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcc0333fcbff20fcc00f
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 1987063297
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3333ccc0f300cc00c0c3000330cc
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80cdc3370f1ff3003103c400d
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcfff20fcb3f23fc8033
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf003f00f033c3cf
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 1987079297
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80cdc3340f13f33fccc3c43cc3333ccc033003030c000cc3333cc
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcc0333fcbff20fcc00f
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 1987095297
noncomputable def c1075tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b4859b66a84d2166d9aa314859b66a882a601d9aa314800766a8ed2001d9aa26a980766a8001201968720a9800050c9aa600014326a48000180000000006020a480001804d20000143134800766a8
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa414000ec955350003b25003b66ee8f26a9d9b6534003166ee8f00000003281ed2166d94d26a98076534c52166d94d3b4800765349aa766d9aa3148007653482a601d94d20a9d9b6534
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244617135784) c1075tll c1075tlr
noncomputable def c1075trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15350000483003b66edf4a9050000483001366edf4953536cdb4d00000194e0800c59bb7d254d43b36d341da36cddc1a4143b36d3409a36cddc106283b377041da0ecddc10628db3770690536cdb4d
noncomputable def c1075trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x768db361bc000376fc7707683b361bc000376fee306283b361bc18a36cd86fa414db3676e9050ecd9db54d43b3676e90500039db0268000e05c000376fc2754d4000e76d53536cd9db
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13268099) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41354583489) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb37766d803b36cd1d9a01940018000), (unpackWindows 14 3 5 0xe801807680c5009a4d5382a7da43148269054d548280048000), c1075t⟩
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tll.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlr.values = true := by
  decide +kernel
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244617135784) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trl.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trr.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13268099) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41354583489) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 1987103297
noncomputable def c1076tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x236230037d8440002400c5607096230037d8447188c00df6110961400000a0c0000000000c0142890000030050a3000000c02361400000a0c
noncomputable def c1076tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c7130da3d8844d85000035da002530da3d88425c4c368f621188dc0d77d84425c7035df6111c71c0d77d8448dc7035df6111c6140000ca5c
noncomputable def c1076tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2594386204740) c1076tlll c1076tllr
noncomputable def c1076tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c4d80035df518d85000da3ca5850a0000df312536000d77d44961400368f296234c368f621000000000c5016142800036895c61400368f29
noncomputable def c1076tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x188d80da3e15225c60368f8549c7180da3e1528dc60368f854a36140037d12a0000000c51c0896140037d12a7185000df44a802580da3e152
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 621052274532177) c1076tlrl c1076tlrr
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 623504926169220) c1076tll c1076tlr
noncomputable def c1076trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x94d80036943f000003147240d850a00000c0f009600003505d88d30d77d16225c4c35df4589c7130d77d1628dc4c35df4589850a00000903
noncomputable def c1076trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c6235df45c4f8dc7177d1713d88dc5df45c4f2588d77d1713c971c5df45c4f8d36000da50fc00095df45c4f0097177d1713dc71c5df45c4f
noncomputable def c1076trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 497906972267583) c1076trll c1076trlr
noncomputable def c1076trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c71c68f8536300025a3e14d8c025c68f8536325c71a3e14d8e37180df463530096037d18d4c97180df4635371c6037d18d4d88d80df46353
noncomputable def c1076trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x8dc6000d751fc97180035d47f71c6000d751fe362368f8536362371a3e14d8c962368f853637188da3e14d8d88d80000d47f
noncomputable def c1076trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 623545113138019) c1076trrl c1076trrr
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 622475481472079) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2555731497314) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xd77c00df0036800d70da3c00c50000c0000), (unpackWindows 27 3 6 0x236237188c962362372371c71c70971c0097188d88dc61c71825c6234d87136094d80096236147185096146234e371371c4c97130094d850a000240000), c1076t⟩
theorem c1076tlll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlll.values = true := by
  decide +kernel
theorem c1076tllr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tllr.values = true := by
  decide +kernel
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2594386204740) c1076tlll c1076tllr (by decide +kernel) c1076tlll_closed c1076tllr_closed
theorem c1076tlrl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlrl.values = true := by
  decide +kernel
theorem c1076tlrr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlrr.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 621052274532177) c1076tlrl c1076tlrr (by decide +kernel) c1076tlrl_closed c1076tlrr_closed
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 623504926169220) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trll.values = true := by
  decide +kernel
theorem c1076trlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trlr.values = true := by
  decide +kernel
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 497906972267583) c1076trll c1076trlr (by decide +kernel) c1076trll_closed c1076trlr_closed
theorem c1076trrl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trrl.values = true := by
  decide +kernel
theorem c1076trrr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trrr.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 623545113138019) c1076trrl c1076trrr (by decide +kernel) c1076trrl_closed c1076trrr_closed
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 622475481472079) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2555731497314) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1987111297
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c30ff033c03f03cc003030c033003c000c
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cdcfc70f10fc40cdff333cc3f33cccc330ccc0f300f1
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3cccf0330ccc0f3ffcb3f23fcbf32ccc8f320fc8033
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfcc3f00f0c3fff3cfccff3003c0cf
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
