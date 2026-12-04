import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c2960M : Machine 4 := unpackMachine4 15403507297
noncomputable def c2960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc3004cccf330fccf3c0ff000c3c3033c3ff0
noncomputable def c2960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ffdfff4c32f3f43fdc304c3d33f73fd
noncomputable def c2960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2960tll c2960tlr
noncomputable def c2960trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbff200fb03e0fcb3f2ccc8f32fcc8ff2
noncomputable def c2960trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffffec0ff0ff0ffb3fec3f8cfef3f8ffe
noncomputable def c2960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2960trl c2960trr
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2960t⟩
theorem c2960tll_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tll.values = true := by
  decide +kernel
theorem c2960tlr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tlr.values = true := by
  decide +kernel
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2960tll c2960tlr (by decide +kernel) c2960tll_closed c2960tlr_closed
theorem c2960trl_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960trl.values = true := by
  decide +kernel
theorem c2960trr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960trr.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2960trl c2960trr (by decide +kernel) c2960trl_closed c2960trr_closed
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 15413107297
noncomputable def c2961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ccf3303ccc333ff00330ccccfc3cf00fc30f000c00f033c0ff0
noncomputable def c2961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f43fd30f4fc1ff04f3d0f070c13304f01ff30c0103073c1
noncomputable def c2961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2961tll c2961tlr
noncomputable def c2961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e0cfb33e00f8ff2ffcb03e0fc8f32fcc83323ff7ffdcccb3f2
noncomputable def c2961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00fcffefff83fe03fb0fecffb03f
noncomputable def c2961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2961trl c2961trr
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2961t⟩
theorem c2961tll_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tll.values = true := by
  decide +kernel
theorem c2961tlr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tlr.values = true := by
  decide +kernel
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2961tll c2961tlr (by decide +kernel) c2961tll_closed c2961tlr_closed
theorem c2961trl_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961trl.values = true := by
  decide +kernel
theorem c2961trr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961trr.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2961trl c2961trr (by decide +kernel) c2961trl_closed c2961trr_closed
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 15416307297
noncomputable def c2962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304c013f33fcc3c07ff03333cf000c0cf03fc3ccc
noncomputable def c2962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f7fc130f73c1f3043c13f04f3d
noncomputable def c2962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2962tll c2962tlr
noncomputable def c2962trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e0cfbff2cfc8ff200f8f32fcc83323ff7ffdccc83f2
noncomputable def c2962trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3fffffb03fccfc3fecff80fe3cfbf3ec3f8ffe
noncomputable def c2962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2962trl c2962trr
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2962t⟩
theorem c2962tll_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tll.values = true := by
  decide +kernel
theorem c2962tlr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tlr.values = true := by
  decide +kernel
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2962tll c2962tlr (by decide +kernel) c2962tll_closed c2962tlr_closed
theorem c2962trl_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962trl.values = true := by
  decide +kernel
theorem c2962trr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962trr.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2962trl c2962trr (by decide +kernel) c2962trl_closed c2962trr_closed
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 16648307297
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f730fd0030400fdc03f730cc0cf3030f0000c0f0300c330c001
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f303ff300e00f38c3ce00fc8c3f20c0cb303200cc80ff2
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 16651507297
noncomputable def c2964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33ff03333ccc33c3cf000c0c30f0c0ff0
noncomputable def c2964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb3fd3ff7ffd33f7cfdc3040fdc3f43fd
noncomputable def c2964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2964tll c2964tlr
noncomputable def c2964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b3f23fcbff23ccbf3230c8332ccc83f2
noncomputable def c2964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffffcec0ff0ff0f3b3ce033b0ce3338fce
noncomputable def c2964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2964trl c2964trr
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2964t⟩
theorem c2964tll_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tll.values = true := by
  decide +kernel
theorem c2964tlr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tlr.values = true := by
  decide +kernel
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2964tll c2964tlr (by decide +kernel) c2964tll_closed c2964tlr_closed
theorem c2964trl_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964trl.values = true := by
  decide +kernel
theorem c2964trr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964trr.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2964trl c2964trr (by decide +kernel) c2964trl_closed c2964trr_closed
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 16667507297
noncomputable def c2965tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00c3c03cf00cfc0f330000c0f0303f0c0ff30
noncomputable def c2965tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33203ff430320f0c83cfd0ff3000c10c3f403fd
noncomputable def c2965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2965tll c2965tlr
noncomputable def c2965trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0e30c3b330e33c38cc0e03fc8c00ecc03b3c0e
noncomputable def c2965trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30fff3fcecf33803ceccf38c0ff
noncomputable def c2965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2965trl c2965trr
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2965t⟩
theorem c2965tll_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tll.values = true := by
  decide +kernel
theorem c2965tlr_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tlr.values = true := by
  decide +kernel
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2965tll c2965tlr (by decide +kernel) c2965tll_closed c2965tlr_closed
theorem c2965trl_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965trl.values = true := by
  decide +kernel
theorem c2965trr_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965trr.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2965trl c2965trr (by decide +kernel) c2965trl_closed c2965trr_closed
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 16677107297
noncomputable def c2966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd0cf3000c10c3f430cc000c0f0300c3c330cc
noncomputable def c2966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fcc3fe300ff303ecc0c8033203fc803fe
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2966t⟩
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tl.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tr.values = true := by
  decide +kernel
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 16680307297
noncomputable def c2967tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf3c0ff000c3c3033c3ff0
noncomputable def c2967tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfd03070c1f0f7cfd
noncomputable def c2967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c2967tll c2967tlr
noncomputable def c2967trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ecfc8ff2ffcbf320ccb3323cc83f2
noncomputable def c2967trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe33fbcfe0ff8ffe
noncomputable def c2967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2967trl c2967trr
noncomputable def c2967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2967tl c2967tr
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2967t⟩
theorem c2967tll_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tll.values = true := by
  decide +kernel
theorem c2967tlr_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tlr.values = true := by
  decide +kernel
theorem c2967tl_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c2967tll c2967tlr (by decide +kernel) c2967tll_closed c2967tlr_closed
theorem c2967trl_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967trl.values = true := by
  decide +kernel
theorem c2967trr_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967trr.values = true := by
  decide +kernel
theorem c2967tr_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2967trl c2967trr (by decide +kernel) c2967trl_closed c2967trr_closed
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2967tl c2967tr (by decide +kernel) c2967tl_closed c2967tr_closed
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 16683507297
noncomputable def c2968tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc0cccf333cf000c3c3033c0ff0
noncomputable def c2968tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03070c133f43fd
noncomputable def c2968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2968tll c2968tlr
noncomputable def c2968trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ecfc8ff2ffcbf320ccb3323cc83f2
noncomputable def c2968trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe33fbcfe0ff8ffe
noncomputable def c2968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2968trl c2968trr
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2968t⟩
theorem c2968tll_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tll.values = true := by
  decide +kernel
theorem c2968tlr_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tlr.values = true := by
  decide +kernel
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2968tll c2968tlr (by decide +kernel) c2968tll_closed c2968tlr_closed
theorem c2968trl_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968trl.values = true := by
  decide +kernel
theorem c2968trr_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968trr.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2968trl c2968trr (by decide +kernel) c2968trl_closed c2968trr_closed
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 16693107297
noncomputable def c2969tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c0ccf0f33c03cf0cc3c00cf0000c0f0300c3c30cf0
noncomputable def c2969tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff003fc30ff033fc0f3f0ff3c033f0ccfc3f3f0
noncomputable def c2969tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c2969tllll c2969tlllr
noncomputable def c2969tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3333c0cc3c3300ccc0033300cccffc0fff0fffc0c0cc
noncomputable def c2969tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cc00f3303cc30f30fcccf33303ccccf333fccc
noncomputable def c2969tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c2969tllrl c2969tllrr
noncomputable def c2969tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2969tlll c2969tllr
noncomputable def c2969tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff33cfcc0ff333fcc03f330fccccf30f3ccfcf30cfcc
noncomputable def c2969tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c1f0f0433c1ccf0703c10030700c100f04c3c1
noncomputable def c2969tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c2969tlrll c2969tlrlr
noncomputable def c2969tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fdcff04ffc1fff07cfc103f070fc133f043fc1
noncomputable def c2969tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffdccff4f3fdfcff7c3fd00ff703fd30ff433fd
noncomputable def c2969tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c2969tlrrl c2969tlrrr
noncomputable def c2969tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c2969tlrl c2969tlrr
noncomputable def c2969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2969tll c2969tlr
noncomputable def c2969trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc83032cc0c80332cfff4fffd33ff7cffd0fff7fffd
noncomputable def c2969trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff320fccb3f323fcc8cf32f0cc80f32c3ccbcf32
noncomputable def c2969trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c2969trlll c2969trllr
noncomputable def c2969trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff20ffcb3ff23ffc8cff2ccfc80ff2c3fcbcff2
noncomputable def c2969trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3e0fcfb3f3e3fcf8cf3ecc0f80f3ec3cfbcf3e
noncomputable def c2969trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2969trlrl c2969trlrr
noncomputable def c2969trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2969trll c2969trlr
noncomputable def c2969trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffbc3fe0cffb33fe00ffb03fecc3f83cfecf3f8c3fe
noncomputable def c2969trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03fffff8003fc00ff3ffe33ffbcffe0fff8fffe
noncomputable def c2969trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c2969trrll c2969trrlr
noncomputable def c2969trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cff303ffc0ff033fc00ffc3cfccf3ff3cff00ff
noncomputable def c2969trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3fff33fc03ffc0fffc3ff
noncomputable def c2969trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52479) c2969trrrl c2969trrrr
noncomputable def c2969trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3903) c2969trrl c2969trrr
noncomputable def c2969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2969trl c2969trr
noncomputable def c2969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2969tl c2969tr
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2969t⟩
theorem c2969tllll_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tllll.values = true := by
  decide +kernel
theorem c2969tlllr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlllr.values = true := by
  decide +kernel
theorem c2969tlll_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c2969tllll c2969tlllr (by decide +kernel) c2969tllll_closed c2969tlllr_closed
theorem c2969tllrl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tllrl.values = true := by
  decide +kernel
theorem c2969tllrr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tllrr.values = true := by
  decide +kernel
theorem c2969tllr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c2969tllrl c2969tllrr (by decide +kernel) c2969tllrl_closed c2969tllrr_closed
theorem c2969tll_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2969tlll c2969tllr (by decide +kernel) c2969tlll_closed c2969tllr_closed
theorem c2969tlrll_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlrll.values = true := by
  decide +kernel
theorem c2969tlrlr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlrlr.values = true := by
  decide +kernel
theorem c2969tlrl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c2969tlrll c2969tlrlr (by decide +kernel) c2969tlrll_closed c2969tlrlr_closed
theorem c2969tlrrl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlrrl.values = true := by
  decide +kernel
theorem c2969tlrrr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlrrr.values = true := by
  decide +kernel
theorem c2969tlrr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c2969tlrrl c2969tlrrr (by decide +kernel) c2969tlrrl_closed c2969tlrrr_closed
theorem c2969tlr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c2969tlrl c2969tlrr (by decide +kernel) c2969tlrl_closed c2969tlrr_closed
theorem c2969tl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2969tll c2969tlr (by decide +kernel) c2969tll_closed c2969tlr_closed
theorem c2969trlll_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trlll.values = true := by
  decide +kernel
theorem c2969trllr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trllr.values = true := by
  decide +kernel
theorem c2969trll_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c2969trlll c2969trllr (by decide +kernel) c2969trlll_closed c2969trllr_closed
theorem c2969trlrl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trlrl.values = true := by
  decide +kernel
theorem c2969trlrr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trlrr.values = true := by
  decide +kernel
theorem c2969trlr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2969trlrl c2969trlrr (by decide +kernel) c2969trlrl_closed c2969trlrr_closed
theorem c2969trl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2969trll c2969trlr (by decide +kernel) c2969trll_closed c2969trlr_closed
theorem c2969trrll_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trrll.values = true := by
  decide +kernel
theorem c2969trrlr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trrlr.values = true := by
  decide +kernel
theorem c2969trrl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c2969trrll c2969trrlr (by decide +kernel) c2969trrll_closed c2969trrlr_closed
theorem c2969trrrl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trrrl.values = true := by
  decide +kernel
theorem c2969trrrr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trrrr.values = true := by
  decide +kernel
theorem c2969trrr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52479) c2969trrrl c2969trrrr (by decide +kernel) c2969trrrl_closed c2969trrrr_closed
theorem c2969trr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3903) c2969trrl c2969trrr (by decide +kernel) c2969trrl_closed c2969trrr_closed
theorem c2969tr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2969trl c2969trr (by decide +kernel) c2969trl_closed c2969trr_closed
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2969tl c2969tr (by decide +kernel) c2969tl_closed c2969tr_closed
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 16696307297
noncomputable def c2970tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x73c00095230000731b454640001e531b5190000794c6d1100000000000c014847000003000001c00034440000700345464
noncomputable def c2970tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d48400036474000094c6c4011d48400036475485331b65c940073e531f523214cf94c7d48c5214c00d9725000000000c401
noncomputable def c2970tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 585829244359820) c2970tlll c2970tllr
noncomputable def c2970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0xc41c0a14dc94c7e35d3d48400001c0a14cf6d994c510001db665314401cf6d994c518537000098d7401cf0d994c513d486531b653400070d994c5100752531f8cb4000031b4591d00002531b647401d40002632d1d486531b653614cf0d994c51
noncomputable def c2970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3430685) c2970tll c2970tlr
noncomputable def c2970trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4dc5d994c7db8000731f8cf521d42d994c7db9485366531b3e3d485b6654cc8000766531b3e0001c02633d48f5210d99533200001994c6c7875210d9953321d42c0000243800000d16470200001b4591c08000031b647024dc5c0000243875216d995332
noncomputable def c2970trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4cf51994c85fc01d46653216f1cf51994c85fe14dc0000d7670075000032d1c01d494c6cb4785372531b5d9c73d4000021271cf50c6d9961933d431b665864cf5000d99619485331f8cf720075000d9961873d40036658600750c6d9961933d400002127
noncomputable def c2970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 360996306210674) c2970trl c2970trr
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 833685250) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x6d994366594c7e531b31b6400d931b4400d16653000090000c0000), (unpackWindows 11 3 6 0xf5211d48614dc4cf5073d40075148538533c01cf0001c0000), c2970t⟩
theorem c2970tlll_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tlll.values = true := by
  decide +kernel
theorem c2970tllr_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tllr.values = true := by
  decide +kernel
theorem c2970tll_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 585829244359820) c2970tlll c2970tllr (by decide +kernel) c2970tlll_closed c2970tllr_closed
theorem c2970tlr_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tlr.values = true := by
  decide +kernel
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3430685) c2970tll c2970tlr (by decide +kernel) c2970tll_closed c2970tlr_closed
theorem c2970trl_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970trl.values = true := by
  decide +kernel
theorem c2970trr_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970trr.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 360996306210674) c2970trl c2970trr (by decide +kernel) c2970trl_closed c2970trr_closed
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 833685250) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 16699507297
noncomputable def c2971tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc0cccf333cf000c3c3033c0ff0
noncomputable def c2971tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03070c133f43fd
noncomputable def c2971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2971tll c2971tlr
noncomputable def c2971trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe3fcbff230f83f2ccc8f32fccb3f2
noncomputable def c2971trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffe33f83fecffbffe
noncomputable def c2971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2971trl c2971trr
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2971t⟩
theorem c2971tll_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tll.values = true := by
  decide +kernel
theorem c2971tlr_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tlr.values = true := by
  decide +kernel
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2971tll c2971tlr (by decide +kernel) c2971tll_closed c2971tlr_closed
theorem c2971trl_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971trl.values = true := by
  decide +kernel
theorem c2971trr_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971trr.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2971trl c2971trr (by decide +kernel) c2971trl_closed c2971trr_closed
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 16702707297
noncomputable def c2972t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff00cc80ff2cc0f800c1000c030f00cf3003fd
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2972t⟩
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972t.values = true := by
  decide +kernel
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 18113907297
noncomputable def c2973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd300c800c1303f7c0fd3c333f0cc000c330300c3c033cc
noncomputable def c2973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303f303ff30033c00fc03f3cfcbf3f200cc833f2ccfc80ff2
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2973t⟩
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tl.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tr.values = true := by
  decide +kernel
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 18945907297
noncomputable def c2974tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33c0cc0c33330cc0033300cc000c030f0cc3c0c0cc
noncomputable def c2974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332c0ff4c3fdf0ff700c13cf33f3cc0030403fd
noncomputable def c2974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c2974tll c2974tlr
noncomputable def c2974trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff2f3fc83ff2cffcb0ff230ccbc33203fc8cff2
noncomputable def c2974trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff300ff303f303fc003f0c0cf30333c0cf003f
noncomputable def c2974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c2974trl c2974trr
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2974t⟩
theorem c2974tll_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tll.values = true := by
  decide +kernel
theorem c2974tlr_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tlr.values = true := by
  decide +kernel
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c2974tll c2974tlr (by decide +kernel) c2974tll_closed c2974tlr_closed
theorem c2974trl_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974trl.values = true := by
  decide +kernel
theorem c2974trr_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974trr.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c2974trl c2974trr (by decide +kernel) c2974trl_closed c2974trr_closed
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 20481907297
noncomputable def c2975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0cc83f2c0fcfcc0304ff000c0cf033303fd
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2975t⟩
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  decide +kernel
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 21765107297
noncomputable def c2976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13330fcc03043f000c00f033c0ff0
noncomputable def c2976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3f23f043fd0cc830e
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2976t⟩
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tl.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tr.values = true := by
  decide +kernel
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 21768307297
noncomputable def c2977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3f20ff43320c383c10304cc1333003033c0ff03f30fc1
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2977t⟩
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  decide +kernel
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 21781107297
noncomputable def c2978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fc30e0cc83f2c0fcfc10304cc1333003033c0ff03f303fd
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2978t⟩
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  decide +kernel
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 21784307297
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304fcc00040c133c0ff000c0c303cc0ccc
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff0cc83f203f43fd00c830e
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 21787507297
noncomputable def c2980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04fcc0304cc133c0ff000c0c303cc0ccc
noncomputable def c2980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fc3f20ff40320cc830e
noncomputable def c2980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2980tl c2980tr
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2980t⟩
theorem c2980tl_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tl.values = true := by
  decide +kernel
theorem c2980tr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tr.values = true := by
  decide +kernel
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2980tl c2980tr (by decide +kernel) c2980tl_closed c2980tr_closed
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 21797107297
noncomputable def c2981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83fd0cc833e3304fcc0304ff000c0cf03330fc1
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2981t⟩
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  decide +kernel
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 21800307297
noncomputable def c2982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83fd0cc833e3304fcc0304ff000c0cf03330fc1
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2982t⟩
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  decide +kernel
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 21813107297
noncomputable def c2983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f300c13304ff000c00f033c0ccc
noncomputable def c2983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fc33e0ff43320fcb03f
noncomputable def c2983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2983tl c2983tr
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2983t⟩
theorem c2983tl_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tl.values = true := by
  decide +kernel
theorem c2983tr_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tr.values = true := by
  decide +kernel
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2983tl c2983tr (by decide +kernel) c2983tl_closed c2983tr_closed
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 21816307297
noncomputable def c2984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fc33e0cc83f2c0fcfc10304cc1333003033c0ff03f303fd
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2984t⟩
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  decide +kernel
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 23169907297
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd00ff433ccc000400c1fc030f0cc000c330300c3c3f0cc
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc0ff2f000fc03f0cfc8f3f200cc8f0f2fc3cbf3f2
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 2) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 2) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 2) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 23233907297
noncomputable def c2986tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cc0cf3030cccc330f0cccc3c0f00c000c030300c3c3f00c
noncomputable def c2986tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccb03fdf0ff70032003f700fdfcf3000c1c030403fd
noncomputable def c2986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c2986tll c2986tlr
noncomputable def c2986trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f23cfcb03f2f0fc833f23c3cbf0f2f0cc830f2cc3c803f2
noncomputable def c2986trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fcc03ff00fcc0ff3ffcbfff203fcb0ff2f3fcbc003
noncomputable def c2986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2986trl c2986trr
noncomputable def c2986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2986tl c2986tr
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2986t⟩
theorem c2986tll_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tll.values = true := by
  decide +kernel
theorem c2986tlr_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tlr.values = true := by
  decide +kernel
theorem c2986tl_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c2986tll c2986tlr (by decide +kernel) c2986tll_closed c2986tlr_closed
theorem c2986trl_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986trl.values = true := by
  decide +kernel
theorem c2986trr_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986trr.values = true := by
  decide +kernel
theorem c2986tr_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2986trl c2986trr (by decide +kernel) c2986trl_closed c2986trr_closed
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2986tl c2986tr (by decide +kernel) c2986tl_closed c2986tr_closed
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 23745907297
noncomputable def c2987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff433cc00307c0fdfc030f0cc000c330300c3c3f0cc
noncomputable def c2987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff03fcbc033f00fcf3f23c3cbf0f20cfcbf3f2
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2987t⟩
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tl.values = true := by
  decide +kernel
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tr.values = true := by
  decide +kernel
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 23937907297
noncomputable def c2988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f20030403fd00cc8f0cc000c030f0fc03033cc
noncomputable def c2988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff3c0cff033f00ffc0330cfcb33f203fcb3033
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2988t⟩
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tl.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tr.values = true := by
  decide +kernel
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 24385907297
noncomputable def c2989tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ccf033033ccccf33000c000c030f0cc3c0c0cc
noncomputable def c2989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332f0ff40332c0ccb03fd0030700c100ff4c3fd
noncomputable def c2989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2989tll c2989tlr
noncomputable def c2989trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffc8fff2fffcbcff203fcb0ff233fc83ff2
noncomputable def c2989trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff003f303fcf3c3f030c33c3ccf0ff3c3
noncomputable def c2989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c2989trl c2989trr
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2989t⟩
theorem c2989tll_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tll.values = true := by
  decide +kernel
theorem c2989tlr_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tlr.values = true := by
  decide +kernel
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2989tll c2989tlr (by decide +kernel) c2989tll_closed c2989tlr_closed
theorem c2989trl_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989trl.values = true := by
  decide +kernel
theorem c2989trr_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989trr.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c2989trl c2989trr (by decide +kernel) c2989trl_closed c2989trr_closed
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 24449907297
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd00ff7c03dc000400c1303f4f0ccfc33030f0000c33030fc03033cc
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03f303fff0c3f000cf0c30cf0cf3f2fcfcbf0f200cc8f0f20cfc80ff2
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 24705907297
noncomputable def c2991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3330fcc0304ff000c033033c030c
noncomputable def c2991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fc3c30fc80c3330cfc3
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2991t⟩
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tl.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tr.values = true := by
  decide +kernel
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 25025907297
noncomputable def c2992tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff433cc00307c0fdfc030f0cc000c330300c3c3f0cc
noncomputable def c2992tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fffc3cc33f3f00ffc0333cfcbf3f203fc8f0f3
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2992t⟩
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tl.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tr.values = true := by
  decide +kernel
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 25345907297
noncomputable def c2993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4fcc03043c13fc0ccc00c0cf00fc03cc
noncomputable def c2993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff30fc8cf30fcf03f
noncomputable def c2993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2993tl c2993tr
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2993t⟩
theorem c2993tl_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tl.values = true := by
  decide +kernel
theorem c2993tr_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tr.values = true := by
  decide +kernel
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2993tl c2993tr (by decide +kernel) c2993tl_closed c2993tr_closed
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 25409907297
noncomputable def c2994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3fcc3f233cf03f0ff4fcc0304ff000c0cf03330332
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2994t⟩
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  decide +kernel
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 16661107397
noncomputable def c2995tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x78e06d7440001300e38b4c0026b000034340026bac703434000070006d74404e6b8d63840c0000700003690000008d63818000000000001809ce6b0000018004e6b0000040c00007ac703690
noncomputable def c2995tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x1b00e358ad04e738d6358ad000000006d89d000008e06d89d04e73000038ad0036bac6b1ae000000000032010036b1c6b1ae00036b00071ae09ce6b1c6b1ae09ce6bac6b1ae000000ac703201
noncomputable def c2995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 83976489804) c2995tll c2995tlr
noncomputable def c2995trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x27300071c4e00273ac6b1c4e04e738d6385a2000130006d5ba000138e06d5ba04e73000005a200273000035a20000000db13820000000064382000008e06438200000c0db138200273ac7035a2
noncomputable def c2995trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1c716dcf00000ac716dcf00013000689af000138e0689af00273ac7089af0000000dae99f00000c0dae99f0001b8d6385da000001c6b1c6e00000ac6b1c6e00273000089af
noncomputable def c2995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 115979027930) c2995trl c2995trr
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 118336215213) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x8d63800e388d63500e35ac6b11c6b1000718e06d0006dac7030000300000), (unpackWindows 5 4 5 0x1b04e73002730001300000), c2995t⟩
theorem c2995tll_closed : every (GhostNGram.checkLocal c2995M c2995S 3) c2995tll.values = true := by
  decide +kernel
theorem c2995tlr_closed : every (GhostNGram.checkLocal c2995M c2995S 3) c2995tlr.values = true := by
  decide +kernel
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 3) c2995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 83976489804) c2995tll c2995tlr (by decide +kernel) c2995tll_closed c2995tlr_closed
theorem c2995trl_closed : every (GhostNGram.checkLocal c2995M c2995S 3) c2995trl.values = true := by
  decide +kernel
theorem c2995trr_closed : every (GhostNGram.checkLocal c2995M c2995S 3) c2995trr.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 3) c2995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 115979027930) c2995trl c2995trr (by decide +kernel) c2995trl_closed c2995trr_closed
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 3) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 118336215213) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 16670707397
noncomputable def c2996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f200cc8f0f200ff4f0fdfc3f7f0320cf30f0ccfc33030f0000c3f030fc03000c1
noncomputable def c2996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3f0fcfcff3ffccfc333f3ccfc0f3f3c0fcf3cefcf380ff23cfcbf3f20cf3bf03f
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2996t⟩
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tl.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tr.values = true := by
  decide +kernel
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 16693107397
noncomputable def c2997tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6f7300e39b4cdef7300e39b4c0001300e39b4cdee6b00003744000070006d7440037300e39b4c00007000036900026b0000343404e6b0000040c00000000001809ce6b00000180dce6b0000040c06e6b00003744
noncomputable def c2997tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6e73000035badee73000035badce73000005a20000000db138204e73000005a200273000035a204e73000038addce73000038ad000000000320106f6b00071a64def6b00071a64000000006d89d0000000064382
noncomputable def c2997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3758096849508) c2997tll c2997tlr
noncomputable def c2997trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x273000089af06e73000089afdef7b00e395da0037b00e395da06f7b00e395da0000000dae99f06f73000715d2def73000715d2dee7300071cce0027300071cce06e7300071cce00373000715d20001b00e395da
noncomputable def c2997trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6f7b1c736dcfdef7b1c736dcf0001b1c736dcfdef7b00e349af000001c736dcf0037b1c736dcf0001b00e349af0037b00e349af06f730006e9af00013000689af003730006e9afdef730006e9af06f7b00e349af
noncomputable def c2997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3921352385923503) c2997trl c2997trr
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 81604826554) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0xe39000710006d0000300000), (unpackWindows 14 4 5 0xdef7b06f7b0037b0001bdef7306f7300373dee7306e73dce7304e73002730001300000), c2997t⟩
theorem c2997tll_closed : every (GhostNGram.checkLocal c2997M c2997S 3) c2997tll.values = true := by
  decide +kernel
theorem c2997tlr_closed : every (GhostNGram.checkLocal c2997M c2997S 3) c2997tlr.values = true := by
  decide +kernel
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 3) c2997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3758096849508) c2997tll c2997tlr (by decide +kernel) c2997tll_closed c2997tlr_closed
theorem c2997trl_closed : every (GhostNGram.checkLocal c2997M c2997S 3) c2997trl.values = true := by
  decide +kernel
theorem c2997trr_closed : every (GhostNGram.checkLocal c2997M c2997S 3) c2997trr.values = true := by
  decide +kernel
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 3) c2997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3921352385923503) c2997trl c2997trr (by decide +kernel) c2997trl_closed c2997trr_closed
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 3) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 81604826554) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 16702707397
noncomputable def c2998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3323c3c803fd3c3f7f0fdfc0c8f0cc0cf3030f0000c3f030fc03000c1
noncomputable def c2998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff03cfc0fff0fffcf03ffc0fcf3fe03fc833fefcff8333f
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2998t⟩
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tl.values = true := by
  decide +kernel
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tr.values = true := by
  decide +kernel
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 1294707437
noncomputable def c2999tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff000f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c2999tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd3ff3ffc33f3cfc0ff00c1
noncomputable def c2999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2999tll c2999tlr
noncomputable def c2999trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8f32fcc83f2fff43320ff73fd3ff7332
noncomputable def c2999trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cfceffc83cecf3bfce
noncomputable def c2999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2999trl c2999trr
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2999t⟩
theorem c2999tll_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tll.values = true := by
  decide +kernel
theorem c2999tlr_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tlr.values = true := by
  decide +kernel
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2999tll c2999tlr (by decide +kernel) c2999tll_closed c2999tlr_closed
theorem c2999trl_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999trl.values = true := by
  decide +kernel
theorem c2999trr_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999trr.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2999trl c2999trr (by decide +kernel) c2999trl_closed c2999trr_closed
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 7694707437
noncomputable def c3000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffcfcf3ff0f0f0cfcf3c3f3033c033000c3c303cc0ff0
noncomputable def c3000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfff383ce3f380cf0cc8ffdfff7cfd03f4cfd0ff43f2
noncomputable def c3000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3000tl c3000tr
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3000t⟩
theorem c3000tl_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tl.values = true := by
  decide +kernel
theorem c3000tr_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tr.values = true := by
  decide +kernel
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3000tl c3000tr (by decide +kernel) c3000tl_closed c3000tr_closed
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 20494707437
noncomputable def c3001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffc33f3cfcfff0ff0ffc0cf000c3c300fc3c3c
noncomputable def c3001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff3f3bfcec3fc3320fc8ffdf3f43fdfff43ce
noncomputable def c3001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3001tl c3001tr
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3001t⟩
theorem c3001tl_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001tl.values = true := by
  decide +kernel
theorem c3001tr_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001tr.values = true := by
  decide +kernel
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3001tl c3001tr (by decide +kernel) c3001tl_closed c3001tr_closed
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 3870707437
noncomputable def c3002tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff333fccc3f0f0fcfc3f0f03cfc0f030f0000c3f030cc3c030fc
noncomputable def c3002tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc8c33230ff7c3fd00ccbf0fd00ff700c1fcff000c13c3f703fd
noncomputable def c3002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c3002tll c3002tlr
noncomputable def c3002trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcbfff2f3fc83ff2cffc80ff2c3fc8c3f200fcb03f2f0fc8cff2
noncomputable def c3002trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0fffc3fcf0f0fc3f3f0f03c3f0f0fccf38f3cefcf38cf0f
noncomputable def c3002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c3002trl c3002trr
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3002t⟩
theorem c3002tll_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tll.values = true := by
  decide +kernel
theorem c3002tlr_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tlr.values = true := by
  decide +kernel
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c3002tll c3002tlr (by decide +kernel) c3002tll_closed c3002tlr_closed
theorem c3002trl_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002trl.values = true := by
  decide +kernel
theorem c3002trr_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002trr.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c3002trl c3002trr (by decide +kernel) c3002trl_closed c3002trr_closed
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 7710707437
noncomputable def c3003tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf34806bdb03cd2bdaf6c0003b3038900000b63aa70003ad9d9ac3cd20001230f34ad9848c0000000060269480001800000b6606000038003890
noncomputable def c3003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a53d5b3b80003e0719dc9a5235b3b82694ed6cee001e6000d310079b3034c4002a35b3ae000aed6ceb8002bd5b3ae000380719dc
noncomputable def c3003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044939193776) c3003tll c3003tlr
noncomputable def c3003trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79f57b5a53cd2b675694f3480035a501e635ed694079ed7b5a50000cc0c8040000071b9d01e7b5b13d0079f56c4f40000000c8040006071b9d
noncomputable def c3003trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfd5b1d3c003af6b64e0001b5b307c0038d6c74f000038dce08079806b62600000190e0800060643820000ceace08079b3ab626
noncomputable def c3003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47830485) c3003trl c3003trr
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32628983028) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x5b3bd5ef6bd8d7b5b3181c4038f56cdad835b19d5af6b00d6cc0c0018000), (unpackWindows 4 3 5 0x1e679a40038000), c3003t⟩
theorem c3003tll_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tll.values = true := by
  decide +kernel
theorem c3003tlr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tlr.values = true := by
  decide +kernel
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044939193776) c3003tll c3003tlr (by decide +kernel) c3003tll_closed c3003tlr_closed
theorem c3003trl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003trl.values = true := by
  decide +kernel
theorem c3003trr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003trr.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47830485) c3003trl c3003trr (by decide +kernel) c3003trl_closed c3003trr_closed
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32628983028) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 16670707437
noncomputable def c3004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd00ff433fc00304f0fdfc0f0f0fc000c3f0300c3c3f0fc
noncomputable def c3004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff3ce03cfc3f3f03fc833ce0cfc8f3f2fcfc8f3ce
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3004t⟩
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tl.values = true := by
  decide +kernel
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tr.values = true := by
  decide +kernel
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 21790707437
noncomputable def c3005tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3daf2bcb09a7601af2c0f3d806bcb09a76bcaf2c000380038900000000060269480001803cd20001230003ad97890
noncomputable def c3005tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3201000ecbc6750f348d6cddc3cd395b3770003ad8f9d401e795b36f007980034c401e6b65d31000380719d4
noncomputable def c3005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32628985276) c3005tll c3005tlr
noncomputable def c3005trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6438201e635e57b4f34e5795ed01e795e57b4f3480035a50000b63ea740000071a9d0000cbc6a74f348d795ed
noncomputable def c3005trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e56c7cf000ebcad938000656cb9f000e35b1f3c079806b6260000c7d4e080000e35382000178d4e08079af2b626
noncomputable def c3005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53363586) c3005trl c3005trr
noncomputable def c3005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47804929) c3005tl c3005tr
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcaf235e56cbb2f100e2b63f2b60d6c5e5601ac0018000), (unpackWindows 4 3 5 0x1e679a40038000), c3005t⟩
theorem c3005tll_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tll.values = true := by
  decide +kernel
theorem c3005tlr_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tlr.values = true := by
  decide +kernel
theorem c3005tl_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32628985276) c3005tll c3005tlr (by decide +kernel) c3005tll_closed c3005tlr_closed
theorem c3005trl_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005trl.values = true := by
  decide +kernel
theorem c3005trr_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005trr.values = true := by
  decide +kernel
theorem c3005tr_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53363586) c3005trl c3005trr (by decide +kernel) c3005trl_closed c3005trr_closed
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47804929) c3005tl c3005tr (by decide +kernel) c3005tl_closed c3005tr_closed
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 1326707437
noncomputable def c3006tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff0c0f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c3006tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd3ff3ffc33f3cfccff00c1
noncomputable def c3006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c3006tll c3006tlr
noncomputable def c3006trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8f32fcc83f2fff43320ff73fd3ff7332
noncomputable def c3006trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffeffc83fecffbffe
noncomputable def c3006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3006trl c3006trr
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3006t⟩
theorem c3006tll_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tll.values = true := by
  decide +kernel
theorem c3006tlr_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tlr.values = true := by
  decide +kernel
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c3006tll c3006tlr (by decide +kernel) c3006tll_closed c3006tlr_closed
theorem c3006trl_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006trl.values = true := by
  decide +kernel
theorem c3006trr_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006trr.values = true := by
  decide +kernel
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3006trl c3006trr (by decide +kernel) c3006trl_closed c3006trr_closed
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 1342707437
noncomputable def c3007tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff303fccc3f0f0fcfc3f0f03cfc0f030f0000c3f030cc3c030fc
noncomputable def c3007tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff4c3fd3c3f7f0fd00ff7f3fc0030733fcf0ff033fc3cff300c1
noncomputable def c3007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c3007tll c3007tlr
noncomputable def c3007trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcbfff2f3fc83ff2cffc80ff2c3fc8c33200ccb0332f0cc8cff2
noncomputable def c3007trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3fcfcf0ff3f3fcf03f3f0fcfccff8f3fefcff8cfcf
noncomputable def c3007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c3007trl c3007trr
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3007t⟩
theorem c3007tll_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tll.values = true := by
  decide +kernel
theorem c3007tlr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tlr.values = true := by
  decide +kernel
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c3007tll c3007tlr (by decide +kernel) c3007tll_closed c3007tlr_closed
theorem c3007trl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trl.values = true := by
  decide +kernel
theorem c3007trr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trr.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c3007trl c3007trr (by decide +kernel) c3007trl_closed c3007trr_closed
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 2622707437
noncomputable def c3008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd00ff400c13cff3f3fc3c3f4f0fcfc3f030f0000c3f030fc0f033fc
noncomputable def c3008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c0fcf3cffbf3fe0ff3cfff2fffc80ff2f0ff403320ffc833fe
noncomputable def c3008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3008tl c3008tr
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3008t⟩
theorem c3008tl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tl.values = true := by
  decide +kernel
theorem c3008tr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tr.values = true := by
  decide +kernel
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3008tl c3008tr (by decide +kernel) c3008tl_closed c3008tr_closed
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
