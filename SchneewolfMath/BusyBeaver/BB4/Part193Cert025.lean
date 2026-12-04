import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c2332M : Machine 4 := unpackMachine4 24065903297
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff4fccff300f1f030ccc00c0cf0f3c3ccc
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff033c0ff0ff0fc8ff2fff4cf2f3cbff2
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 24148967297
noncomputable def c2333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333f0c333030c00c0330f030f0c
noncomputable def c2333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8ff1ffc7cf1ff300f133c43f1
noncomputable def c2333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2333tll c2333tlr
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ff3f3c3cc3f3c0ff333ff3b0330f383f23fcbff23f380f3
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333tll_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tll.values = true := by
  decide +kernel
theorem c2333tlr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tlr.values = true := by
  decide +kernel
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2333tll c2333tlr (by decide +kernel) c2333tll_closed c2333tlr_closed
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 24158567297
noncomputable def c2334tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30f0c00c0c0cf033f0c
noncomputable def c2334tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233cbcf20fcbff133c7cf13fc40f2
noncomputable def c2334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2334tll c2334tlr
noncomputable def c2334trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff3b0330ccc3ce0338ccef338fce
noncomputable def c2334trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffff3fc3ff33fcfcf03f0cfcf3f
noncomputable def c2334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2334trl c2334trr
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334tll_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tll.values = true := by
  decide +kernel
theorem c2334tlr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tlr.values = true := by
  decide +kernel
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2334tll c2334tlr (by decide +kernel) c2334tll_closed c2334tlr_closed
theorem c2334trl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334trl.values = true := by
  decide +kernel
theorem c2334trr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334trr.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2334trl c2334trr (by decide +kernel) c2334trl_closed c2334trr_closed
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 24180967297
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f133c8cf1ff300f1f3c7ccc0f33c0c00c03f03330fcc
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcffefffbff20fc8ff20ffb033
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 24190567297
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fc83f133c7cf133c8fccff30ccc00c3c0cf3300f1
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc3fc3ffcfff0330fccffeffc83fefffb03f
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 24276967297
noncomputable def c2337tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc30cccf33030c00c0330f030f0c
noncomputable def c2337tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bff20f383f203c4cf2f3c8ff2
noncomputable def c2337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2337tll c2337tlr
noncomputable def c2337trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfcf30fcf0f3c0cf33303cccf3
noncomputable def c2337trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ffffcf03fccfc3ff
noncomputable def c2337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2337trl c2337trr
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2337t⟩
theorem c2337tll_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tll.values = true := by
  decide +kernel
theorem c2337tlr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tlr.values = true := by
  decide +kernel
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2337tll c2337tlr (by decide +kernel) c2337tll_closed c2337tlr_closed
theorem c2337trl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337trl.values = true := by
  decide +kernel
theorem c2337trr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337trr.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2337trl c2337trr (by decide +kernel) c2337trl_closed c2337trr_closed
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 24308967297
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc8ff233c80f10fc7cf23f33ccc0f33c0c00c03f03333fcc
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff03ff0ffcffccf3f3cfffe0ff8ffec0cf03f
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 24385767297
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f000cff2ffc8cc30fc80f1c3c4ccc00c300cf3333f2
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 24449775297
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0ffff2cfc8ff2330f0f1c037ccc00c0ccc03c43f2
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 24449815297
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33f03343f2330c0f1c03433000c0c30333330d
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 24449895297
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccc30ff73fd0fc8fc3
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 24516967297
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0ff00e3fcbff2330f0f10fcbccc00c0ccc03c73f2
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 24568167297
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f13fc40f100c0ccc3f30cf1
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccc3c3f83fecff8fc3
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 24574567297
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303fc0f8cc303c403033303f2
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 24705767297
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0c3330f03f33300f100c03300c303f2
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 24769775297
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f0c3f2330f03f0fc4fcc03c43f000c00f0333030d
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 24769783297
noncomputable def c2348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc8cc303c4030333030d
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2348t⟩
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  decide +kernel
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 24769815297
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0fc30d00c0ccc03c43f2
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 24769831297
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334fcc03c430d33c0ff000c0c303cc0ccc
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fccc300c83320fc8fc3
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 24769855297
noncomputable def c2351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff43f2330c0f100c0cf0333033d
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2351t⟩
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  decide +kernel
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 24769879297
noncomputable def c2352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc8cc303c4030333033d
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2352t⟩
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  decide +kernel
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 24769895297
noncomputable def c2353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fccc33f0f33f0cf40f10fc4ccc00c00f03f303f2
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2353t⟩
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  decide +kernel
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 24769903297
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0fc33d00c0ccc03c43f2
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 24836967297
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f0c30e330f03f0fc4fcc03c43f000c00f033303f2
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 24840167297
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0c38cc303c403033303f2
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 24852967297
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0fc3f200c0ccc03c430e
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 24878567297
noncomputable def c2358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0cf8cc303c403033303f2
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2358t⟩
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  decide +kernel
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 24884967297
noncomputable def c2359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fccc33f0f33f0fc80f10fc4ccc00c00f03f3033e
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2359t⟩
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  decide +kernel
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 24888167297
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0fc3f200c0ccc03c433e
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 25025815297
noncomputable def c2361tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xefc3e4500038003914000e3c3e452aaa800050c00000000602aa480001808e9200006023aa800050c
noncomputable def c2361tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e201e34d23aae1f87a801e200034d2aaae1f87a8aaaa01e1ea016a80787a88eaa01e1ea016ae1f87a8
noncomputable def c2361tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102730524) c2361tlll c2361tllr
noncomputable def c2361tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e201e1fa23aae1f853c000187e1f62aaae1f853caaaa01e14f016a807853c8eaa01e14f016ae1f853c
noncomputable def c2361tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xefc3f114f1d0003c25000e3c3f116d550003c250000000ca040003f0f2815554000f0975550003c25
noncomputable def c2361tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32449202152) c2361tlrl c2361tlrr
noncomputable def c2361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32449203508) c2361tll c2361tlr
noncomputable def c2361trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cfc3f156d553f0fc55d554fc3f154f1d0f0fc55b5543c3f1575550f0fc55002c3c3f1555553f0fc55
noncomputable def c2361trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e587e1afc079000068f01e401e1aff555000048300000194e0800061e53825554000120cf1d0000483
noncomputable def c2361trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038642904149) c2361trll c2361trlr
noncomputable def c2361trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c74fc3eb8f5553f0fae3002cfc3eb8d5553f0fae3002c3c3eb8cf1d0f0fae3b554fc3eb8ed550f0fae33c74000eb8d5550f0fae3b554000eb8c0038f0d8cb000efc3632d5550003ae3d554000eb8f5550f0fae3
noncomputable def c2361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939579595) c2361trl c2361trr
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465941818453) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x30fc00787e1e3c3c0018000), (unpackWindows 11 3 5 0x78e800b475505ab5554078eaaab554aaa80038000), c2361t⟩
theorem c2361tlll_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tlll.values = true := by
  decide +kernel
theorem c2361tllr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tllr.values = true := by
  decide +kernel
theorem c2361tll_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102730524) c2361tlll c2361tllr (by decide +kernel) c2361tlll_closed c2361tllr_closed
theorem c2361tlrl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tlrl.values = true := by
  decide +kernel
theorem c2361tlrr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tlrr.values = true := by
  decide +kernel
theorem c2361tlr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32449202152) c2361tlrl c2361tlrr (by decide +kernel) c2361tlrl_closed c2361tlrr_closed
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32449203508) c2361tll c2361tlr (by decide +kernel) c2361tll_closed c2361tlr_closed
theorem c2361trll_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trll.values = true := by
  decide +kernel
theorem c2361trlr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trlr.values = true := by
  decide +kernel
theorem c2361trl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038642904149) c2361trll c2361trlr (by decide +kernel) c2361trll_closed c2361trlr_closed
theorem c2361trr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trr.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939579595) c2361trl c2361trr (by decide +kernel) c2361trl_closed c2361trr_closed
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465941818453) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 25025895297
noncomputable def c2362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3030cc3c333f0ccfcfc0f00c000c330303cfc3f00c
noncomputable def c2362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff7c0fd0fff4fffd3ff33ffccfcf300fcc0ff3000f1
noncomputable def c2362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2362tll c2362tlr
noncomputable def c2362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcff3f303fcc3ff3fc3cc33f3f00cc30f33c3ccf3f3
noncomputable def c2362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03ff300ffc03f303fcc3ff
noncomputable def c2362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c2362trl c2362trr
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2362t⟩
theorem c2362tll_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tll.values = true := by
  decide +kernel
theorem c2362tlr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tlr.values = true := by
  decide +kernel
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2362tll c2362tlr (by decide +kernel) c2362tll_closed c2362tlr_closed
theorem c2362trl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362trl.values = true := by
  decide +kernel
theorem c2362trr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362trr.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c2362trl c2362trr (by decide +kernel) c2362trl_closed c2362trr_closed
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 25025911297
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c30f033ccc
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3cfff20fcb3f23fcb033
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 25089839297
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23c37f0d3334c0d00c0ccc03c7c0d
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc33fccff03f33cc3f300fcc3f
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 25089895297
noncomputable def c2365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc8cf303c40303333c3d
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2365t⟩
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  decide +kernel
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 25089903297
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c0ccc3f303f1
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccf33ff7ffd0fc8ff3
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 25089919297
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff40f100c0ccc3f33c3d
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcfff03f33cc3f33fcf0ff
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 25156967297
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf1c3c4cf10fc8cccf3300cc00c3030c3300f1
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc3cccf3f3ccfceff383ce303bc0ecf380f3
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 25182567297
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccef038f0efc383f200c0ccc03c4c0e
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc33fccff03f33cc3f300fcc3f
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 25204967297
noncomputable def c2370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303ff0f8cf303c403033303f2
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2370t⟩
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  decide +kernel
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 25211367297
noncomputable def c2371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fccf33ffbffe3fcfcfef0f8cfe03c40303330fcc0fc83fe
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2371t⟩
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  decide +kernel
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 25214567297
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef0f8cfef3f80f100c0ccc3f303f2
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcfff03f33cc3f33fcf0ff
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 25345767297
noncomputable def c2373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f0fccff303fc3f203c43f10f300300fc0ccc3f30cf3
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2373t⟩
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  decide +kernel
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 25409775297
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10f343cc00c00cc3330fcc
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f33cc3f33fcf03f
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 25409799297
noncomputable def c2375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fc3f33fcc0ff0fc83f10f34fcc00c0ccc03c4cf3
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2375t⟩
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  decide +kernel
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 25409815297
noncomputable def c2376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f33ccff3ccfc0f10f34ccc00c03303f303f2
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2376t⟩
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  decide +kernel
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 25409831297
noncomputable def c2377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3fcc3f233cf03f0f34fcc03c4ff000c0cf03330332
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2377t⟩
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  decide +kernel
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 25409839297
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f33ccff3ccfc3cd0fc8fcc00c0ccc03c4333
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 25409855297
noncomputable def c2379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc8cf303c403033303fd
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2379t⟩
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  decide +kernel
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 25409879297
noncomputable def c2380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3ffcfff0ff3fcf03f33fccf30ff43f203c40303330fcc0fc43f3
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2380t⟩
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  decide +kernel
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 25409895297
noncomputable def c2381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcff30fc8cf3c0fc0f10fc4ccc00c03f03f303fd
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2381t⟩
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  decide +kernel
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 25409903297
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff33ccff3c0fc3f10ff4fcc00c0ccc03c43f2
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 25409911297
noncomputable def c2383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffccf33fcf03f03c43fd00c0ccc3f303f2
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2383t⟩
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  decide +kernel
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 25409919297
noncomputable def c2384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcff333cc3f3c0fc3f10ff4fcc00c0ccc03c43f2
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2384t⟩
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  decide +kernel
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 25492967297
noncomputable def c2385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f33ccff3ccfc0f10fc8ccc00c03303f303ce
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2385t⟩
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  decide +kernel
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 25524967297
noncomputable def c2386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcff30ff8cf3c0fc0f10fc4ccc00c03f03f303f2
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2386t⟩
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  decide +kernel
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 25528167297
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff33ccff3c0fc3f10fc8fcc00c0ccc03c43fe
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 78591357
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 142591357
noncomputable def c2389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3800303c80cd00c83f2003403103c4c0c00c0c30333030d
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2389t⟩
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  decide +kernel
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 206591357
noncomputable def c2390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2390t⟩
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  decide +kernel
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 270591357
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 398591357
noncomputable def c2392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2392t⟩
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  decide +kernel
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 462591357
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3800303c80cd00c83f2003403103c4c0c00c0c30333030d
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 526591357
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 590591357
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 718591357
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 846591357
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330d3c3700dc3c400d0c34cccf333c3000c0c3030300f1
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038033cfc8ff200380f2c3c8032c334ccd30c83f2
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 910591357
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3300ccc330fc803203c800e0c340f10034c0c00c0c3033300cd
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 1038591357
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f200380320c340cd03c83f13f300f1303003030c00f0333000d
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 1102591357
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 1166591357
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 1230591357
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc03303cc3f200c80f2003830d03c400d333003030c0c0c3f300cd
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 286591357
noncomputable def c2403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2403t⟩
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  decide +kernel
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 926591357
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3300ccc330fc803203c800e0c340f10034c0c00c0c3033300cd
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 174591357
noncomputable def c2405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d0c3400d03c70f1c034cccf330c0c00c0c30f033031
noncomputable def c2405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e300f3f233c83f23fcb03203cb0cd3c340cd00cb0f2
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2405t⟩
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tl.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tr.values = true := by
  decide +kernel
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 238591357
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc370f1003700d3333ccc00c0c3030300f1
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c3f2cfc8ff2c0c80f203370cd00cb0f2
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 302591357
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc34f0d003700d0c37ccc03c4c0c00c0c3033330f1
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300cff200f8003c3c83f2c33403203cb3f2
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 430591357
noncomputable def c2408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030fc803e00c830d03340f203c4ccc00c400c00c0c30303000d
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2408t⟩
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  decide +kernel
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 494591357
noncomputable def c2409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e300c0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2409t⟩
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  decide +kernel
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 558591357
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e300c0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 750591357
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730dc3c400dc034cccf333c3000c0c3030300f1
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c33cfc8ff200f80f2c3c8ccd03370cd00c83f2
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 878591357
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d0c3400dc03730d03c4cccf333c3000c0c3030330f1
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33ffcb3f23fc803ec3cbc3203cbccdc334ccd00c83f2
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 942591357
noncomputable def c2413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc330fc803203c803e0c340f10034c0c00c0c3033300cd
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2413t⟩
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  decide +kernel
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 1134591357
noncomputable def c2414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cc0f203340320fc80f10034c0c00c0c30333030d
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2414t⟩
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  decide +kernel
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 129799357
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c30d03c83f200c40f100c0c0c333000d
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 196999357
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30fc800e03c4030333030d
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 212999357
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30fc800e03c4030333030d
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 244999357
noncomputable def c2418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f83f200f83fe0fc4fcc03c43f000c00f0333030d
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2418t⟩
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  decide +kernel
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 248199357
noncomputable def c2419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30fc803e03c4030333030d
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2419t⟩
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  decide +kernel
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 254599357
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30fc803e03c4030333030d
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 4097799357
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320fc80c303c430d00c0c3033300cd
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 16897799357
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dc3c430dcc37ccc00c3c3033300f1
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0c300fcff230c83f2cfc80c3
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 4545799357
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003c3f2033403200cc0f10034c0c00c0c30333030d
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 17345799357
noncomputable def c2424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730dc3c400dc034cccf333c3000c0c3030300f1
noncomputable def c2424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f00cc0f3c3cc3f2cfc8ccd03370cd30c8ff2
noncomputable def c2424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2424tl c2424tr
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2424t⟩
theorem c2424tl_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424tl.values = true := by
  decide +kernel
theorem c2424tr_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424tr.values = true := by
  decide +kernel
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2424tl c2424tr (by decide +kernel) c2424tl_closed c2424tr_closed
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 772999357
noncomputable def c2425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc034c0dc3c4c3103c400d00c4cccf330c0c00c000cf033031
noncomputable def c2425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300cc0cec33b033cfc8cf20fc80f2cc34f0dc3c8ff2
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2425t⟩
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tl.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tr.values = true := by
  decide +kernel
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 776199357
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3400d303430d30c40f100c0cccf3330f1
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc0ce0fcb3f23fcb0ce
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 792199357
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x49a5b46b6400046b68c900015ada32412680b68a900011b3a47400056ce91d000168da324126800050d6a920000a040000003281000f1ad9d100000000180000e000dc50003da36744000f5ad9d10000006e91d
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x956b66bb002568d9aec00946b66bb9354000120c00946b5b3600255ad6cd800900036bb00245b46cd800056d138293540016c980000065382049b1ad6b64126d6b5ad900011b44e080095a35b36
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79148833497) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15ada35b5a36016d5ad635ada352da200140018000), (unpackWindows 4 3 5 0x2409364d50000), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79148833497) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 804999357
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0c370f1003700df330c3100c0c0c33300f1
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33fc80fe3c343f2cfcb0fe
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 808199357
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330dc3c4c0d0c34c3100c0cccf3300f1
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0fe0fcb3f23fcb0fe
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 827399357
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330dc3c4c0d0c34c3100c0cccf3300f1
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0fe0fcb3f23fcb0fe
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 891399357
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e03f830d00c0ccc03c43f2
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 4737799357
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33430dcc34f0df3300f100c0c3033330f1
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cf0f3003f3f200cb0320fc8ff2
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 8577799357
noncomputable def c2433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ff0cc0f300cc0f20fc8c33003403103c4c0c00c000c333030d
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2433t⟩
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  decide +kernel
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 17537799357
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d333430dcc34f0df3300f100c3c3033330f1
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f3c3cf03fcfc8ff230cbc320fcbff2
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 21377799357
noncomputable def c2435t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03f0c3cc303f00ccc0cf200fc800f3030340331003c400cc000c0330c0c330030d
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2435t⟩
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435t.values = true := by
  decide +kernel
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 22657799357
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0fc80f300fc30d00c0ccc03c40cd
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 4097839357
noncomputable def c2437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c000f00fc80c0300c0c030d0033430cc000c03030003c40032
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c2437t⟩
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437t.values = true := by
  decide +kernel
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 16897839357
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc00c3000fc0c030c3c803f200c0c30cd0c034030d0c33000303c0c0f00c003c43032
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 2113839357
noncomputable def c2439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc0fc3ff033300f000c3c30fcc3cf0
noncomputable def c2439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cc83f200ccfcd0fc430d3334c32
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2439t⟩
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tl.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tr.values = true := by
  decide +kernel
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 8513839357
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3f200ccc323334fcd3cc80f13330fccf3c0030f0c3f30ffc030d
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 9793839357
noncomputable def c2441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c2441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f20fc80333f34c32003430d3334f32
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2441t⟩
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tl.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tr.values = true := by
  decide +kernel
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 11073839357
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0dff300f1f333f0c3330fccffc3f30f3c3c3000c0c303cc3c0c
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f00cc3f23fc83333cc803230c8ccd3c340cd3f34cf2
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 21313839357
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0ccc3f300f000c3c30fcc3cf0
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3f200ccc320c34ccd3f34f32
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 22593839357
noncomputable def c2444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f200ccc323334fcd3cc80f13330fccf3c0030f0c3f30ffc030d
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2444t⟩
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  decide +kernel
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 23873839357
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03c83f200ccc320c34ccd3f34f32
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 4737839357
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00f3c3cff0f33cccc0c330cccff333f00c8030df033430cc000c33030003c403f2
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 8577839357
noncomputable def c2447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d03c400d3034f0c3330c0c00c000cf030031
noncomputable def c2447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf330fc803330cff33
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2447t⟩
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tl.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tr.values = true := by
  decide +kernel
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 9857839357
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d03c800d3037c0d333003100c0c0c3c300f1
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c00f303fc0f3ccff3300ccc33f0cfcf3
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 17537839357
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cbf03200c34f0cdfc33400f13c037f00c000c3f0300c333f00d
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfcf03ffc0fc333f0ccccf0f3fc3c803f2030cc303f
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 21377839357
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0d003430d03c7fcc0cc43f1f3300cc3330c0c00c00f03c30fcc
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff30ffff300ffc3ffccfc333ccc03303c83f230cfcf3
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 22657839357
noncomputable def c2451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfccd0fc80330c340cd00c0ccc03c4ccd
noncomputable def c2451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccf30cccf33fccfcf3
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2451t⟩
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tl.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tr.values = true := by
  decide +kernel
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 222663357
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30303383ce03c803d0cf43f233c4c3103c4ccc00c0c0c3f30ff1
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 78671357
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf4f3d30f7c3d0cf7ccc03c7c0c00c3c3033330f1
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00f3f23fcbff233cbcf233f7cfdf0c83f2
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 142671357
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333df0f433dc0f70f100f4c3d00c4cccf330c0c00c3c30f0300f1
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003ffcbc0ecfcbcf20fc8ff2c3cbc3203cbcfdfcf4cfd30c8cf2
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 206671357
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d0cf4c3df0f733d03c4cccf333c3000c0c30f0330f1
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b003ffcb3f23fc8c0ef3cbc3233cbcfdc3f4cfd00c83f2
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 270671357
noncomputable def c2456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf4f3d30f7c3d0cf7ccc03c7c0c00c3c3033330f1
noncomputable def c2456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0033fcbff2f03bcf20fcbc3233f7cfd33cb3f2
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2456t⟩
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  decide +kernel
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 398671357
noncomputable def c2457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03c4c3df0f7c0c00c0c30f0c0ccc
noncomputable def c2457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0ef038cf233f7cfdf0c83f2
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2457t⟩
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tl.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tr.values = true := by
  decide +kernel
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 526671357
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c3f2f03bc32f3f4c3233c833d30f7c3d3330030f0c3c0c03c4cfd
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 718671357
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d0cf4c3df0f733d03c4cccf333c3000c0c30f0330f1
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cfff2cfc8ff23038cf2f3cbcfdc3f4cfdf0c83f2
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 846671357
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf4f3d30f7c3d0cf7ccc03c7c0c00c3c3033330f1
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b033cfc8ff2ffc8cf2f3c8c3233f7cfdf0c83f2
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 910671357
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf433d30f7c3dccf7ccc03c7c0c00c3c3033330f1
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33ffcbc0ec0cc3f2cfc8cf2f3f7c32f3c8ff2
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 1166671357
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc3f2f038cf2f3f7c32f3c833d30f7c3d3330030f0c3c0c03c4cfd
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 1310671357
noncomputable def c2463tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x19b67a629c66d4e98a70fb67a629c85e9e99dc21793a67700169e99dc0fb53a629c66d000693001c00cc1485e0004ca21ac0003000000000c021440003003d500020300593a6770
noncomputable def c2463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x661a67a5e4f8400d9ad661013a5e400299e9593e1013a5e4f8699e9796610036514002790f1d3e1003651400000c501007a6792921ae99e4a40000cc3c7403c022155
noncomputable def c2463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144619922596) c2463tll c2463tlr
noncomputable def c2463trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x661000ada803d3a5c863e100044880027a4702859000283803c00d532859a6286d616406a1b500fa6286d4f867919ad3e14e466b59853919ad6619e466b4000314702
noncomputable def c2463trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x3e1a5c799d986971e673e100a799e16699ed92000a5c58fd984029e67859013b648f867a6b8a6619e9ae28f853a6b8a00f9e9721a1667a5c866614e9ae2803e99ed92
noncomputable def c2463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 143432244358) c2463trl c2463trr
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 109588830637) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x9e94e9a67013003000), (unpackWindows 5 2 6 0x6613e185900f000), c2463t⟩
theorem c2463tll_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tll.values = true := by
  decide +kernel
theorem c2463tlr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tlr.values = true := by
  decide +kernel
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144619922596) c2463tll c2463tlr (by decide +kernel) c2463tll_closed c2463tlr_closed
theorem c2463trl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trl.values = true := by
  decide +kernel
theorem c2463trr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trr.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 143432244358) c2463trl c2463trr (by decide +kernel) c2463trl_closed c2463trr_closed
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 109588830637) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 7710671357
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f403103c403d3033c0c00c3c300030ccc
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f2f038c0ff0c80f233f7cfd30c8cf2
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 8990671357
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00f4c3df0f4ccc00c3c30f0300f1
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc0e303ccf2f3f4c32f0c83f2
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 10270671357
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd003c4303d00cf4f00c000c03030fc0c030cc
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03ff00e0003c03f2000c8f0320c3c8300e
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 20510671357
noncomputable def c2467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf030f0cfc33cf000c3c30fcc0c0c
noncomputable def c2467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df0f433d3cf403df33033103c4c3d
noncomputable def c2467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2467tll c2467tlr
noncomputable def c2467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23ccbf3203c8c32f3f4ffdfff7c32
noncomputable def c2467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcce0fcbc0efc38c3f
noncomputable def c2467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2467trl c2467trr
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467tll_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tll.values = true := by
  decide +kernel
theorem c2467tlr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tlr.values = true := by
  decide +kernel
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2467tll c2467tlr (by decide +kernel) c2467tll_closed c2467tlr_closed
theorem c2467trl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467trl.values = true := by
  decide +kernel
theorem c2467trr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467trr.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2467trl c2467trr (by decide +kernel) c2467trl_closed c2467trr_closed
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 21790671357
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd30f7c3d0cf4ccc00c3c30f0300f1
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff03803f30fc3f2f3f7c3233c8c0e
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 174671357
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f130f4ccc00c3c30f033031
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3f2f0f8cf233f7cfdf0cbcf2
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 238671357
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d0cf4c3df0f733d03c4cccf333c3000c0c30f0330f1
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03ffcb3f23fc8c3ef3cbc3233cbcfdc3f4cfdc0c83f2
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 302671357
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf433d30f7c3dccf7ccc03c7c0c00c3c3033330f1
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc03ffcbc3e000c3f2cfc8cf2f3f7c32f3c8ff2
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 430671357
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c403d30f7c0c00c3c303030ccc
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3f2f0fbc3233f7cfd30c8cf2
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 494671357
noncomputable def c2473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c030fcbc3ef0c8cfdf3f4cf2f0f40f130f7c0c00c3c30333033d
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2473t⟩
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  decide +kernel
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 558671357
noncomputable def c2474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0f8cf2f3f7c320fc833d30f7c3d3330030f0c3c0c03c4cfd
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2474t⟩
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  decide +kernel
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 750671357
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330fcbc3ef0c8cfdf3f4cf2f0f40f130f7c0c00c3c30333033d
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 878671357
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330fcbc3ef0c8cfdf3f4cf2f0f40f130f7c0c00c3c30333033d
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 942671357
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330fcbc3ef0c8cfdf3f4cf2f0f40f130f7c0c00c3c30333033d
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 1070671357
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03c4c3df0f4ccc00c3c30f033ccc
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3c83f2f0fbc32fcf4cfdf3f4cf2
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 1134671357
noncomputable def c2479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330fcbc3ef0c8cfdf3f4cf2f0f40f130f7c0c00c3c30333033d
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2479t⟩
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  decide +kernel
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 7742671357
noncomputable def c2480tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c3333c0c0c30f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2480tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d03c403d3f33fcc00c4c3d
noncomputable def c2480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2480tll c2480tlr
noncomputable def c2480trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbf3203c8cf230cbc32f3f4ffdfff4f32
noncomputable def c2480trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffcfbcfe3fcbff2f0fbffe
noncomputable def c2480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2480trl c2480trr
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2480t⟩
theorem c2480tll_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tll.values = true := by
  decide +kernel
theorem c2480tlr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tlr.values = true := by
  decide +kernel
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2480tll c2480tlr (by decide +kernel) c2480tll_closed c2480tlr_closed
theorem c2480trl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480trl.values = true := by
  decide +kernel
theorem c2480trr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480trr.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2480trl c2480trr (by decide +kernel) c2480trl_closed c2480trr_closed
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 9022671357
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf4ccc00c3c30f0300f1
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf0fcbc3e333ccf233f7cfdf0cbcf2
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 10302671357
noncomputable def c2482tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c030f30cfcfc03ff0fffc03cf0ff3c030f0000c3f030fc3c033f0
noncomputable def c2482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd3fff4f0fd00ff4f3fd0c0f43c3d0c3303ccc003c4033d
noncomputable def c2482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c2482tll c2482tlr
noncomputable def c2482trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fbf0fefc0f8333e0fcf830f20f3c80f3200cc8f3323fcc803f2
noncomputable def c2482trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3c0ccf00f3cf3cf0fffbfffeff3f833fefcff8f0cf
noncomputable def c2482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2482trl c2482trr
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2482t⟩
theorem c2482tll_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tll.values = true := by
  decide +kernel
theorem c2482tlr_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tlr.values = true := by
  decide +kernel
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c2482tll c2482tlr (by decide +kernel) c2482tll_closed c2482tlr_closed
theorem c2482trl_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482trl.values = true := by
  decide +kernel
theorem c2482trr_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482trr.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2482trl c2482trr (by decide +kernel) c2482trl_closed c2482trr_closed
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 20542671357
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d03c403d3f33fcc0cc4c3d
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbf3203c8cf230cbc32f3f4ffdfff4f32
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffcfbcfe3fcbff2f0fbffe
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 21822671357
noncomputable def c2484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30ccc00c3c30f033ccc
noncomputable def c2484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f4f3d30f7c3d0cf7f3d
noncomputable def c2484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2484tll c2484tlr
noncomputable def c2484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffcbcf2fff7c3233c83f2
noncomputable def c2484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f8ffefffbcff
noncomputable def c2484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2484trl c2484trr
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2484t⟩
theorem c2484tll_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tll.values = true := by
  decide +kernel
theorem c2484tlr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tlr.values = true := by
  decide +kernel
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2484tll c2484tlr (by decide +kernel) c2484tll_closed c2484tlr_closed
theorem c2484trl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484trl.values = true := by
  decide +kernel
theorem c2484trr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484trr.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2484trl c2484trr (by decide +kernel) c2484trl_closed c2484trr_closed
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 23102671357
noncomputable def c2485tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2d8c02e87cb637dda1f0f95d7e6743e52df99d2b94b7e674ae575f99d001c00cc14ae500048b2d6c0003000000000c021440003003d5000203001df7685c
noncomputable def c2485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xb6b012b65403df9ad95aed2e8ae34fb5da2b8daed768ae34fb400eb6daed003adb4f8400d9450000cc3c74001da0f1d00f0088554fb4ba2b8d
noncomputable def c2485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50433) c2485tll c2485tlr
noncomputable def c2485trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x3ed75f8e6abb5d7e39a00f2df7618fb4b7e39aaed2df8e68f8400112200f00354ca164000b0e0000c51c08001d5c702b6b0002c3abb4001b4a
noncomputable def c2485trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x3ed7dd7ebebb5f75faf3e100b7d9cfb402dfafaed00b7ebc03dd7ddb6b6b75f76d803cb7ddb600f7dd968adadf765a2b6b2df76d8001f7573f
noncomputable def c2485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 196159399330) c2485trl c2485trr
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 196192349589) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x75f2df7dd00b003000), (unpackWindows 6 2 6 0xaed3edb6b3e100f000), c2485t⟩
theorem c2485tll_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tll.values = true := by
  decide +kernel
theorem c2485tlr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tlr.values = true := by
  decide +kernel
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50433) c2485tll c2485tlr (by decide +kernel) c2485tll_closed c2485tlr_closed
theorem c2485trl_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485trl.values = true := by
  decide +kernel
theorem c2485trr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485trr.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 196159399330) c2485trl c2485trr (by decide +kernel) c2485trl_closed c2485trr_closed
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 196192349589) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 85079357
noncomputable def c2486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce330c0f10cf43f2cc30ccc00c0330c030c31
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2486t⟩
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  decide +kernel
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 94679357
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccc330ccccf3300c00c00f00fc330c
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30338303330c33d3cc40f10fc43f2
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 117079357
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30ccccf3330c00c03f0c0330cc
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0fe330c33d3cc40f10fc43f2
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 120279357
noncomputable def c2489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c0fe330c33d03c43f10fc8c31cf30fccc330030c03330c3330f31
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2489t⟩
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  decide +kernel
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 126679357
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c73cc3f30ccc03330cc0f3330cc030c0cc3c0030c0c3330cfc0f0c
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3330c3c3300c0fe0ff8f0303c803d0cf4cf13cc40f13fc43f2
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 129879357
noncomputable def c2491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dc0f4c3df0f703103c4ccc00c3c0cf3330f1
noncomputable def c2491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fff2300fc030fcb3f2fcf4cf2f3c8ff2
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2491t⟩
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tl.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tr.values = true := by
  decide +kernel
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 197079357
noncomputable def c2492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f00e330cff20fcb3f2ffc8f3d0cf733d03c40303333cccc3c7f3d
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2492t⟩
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  decide +kernel
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 248279357
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3cff8cc3c3f83f2c0f83fe3fc4cf10fc4fcc00c0ccc03c433d
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 254679357
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fcb03e03c4030333033d
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 1537879357
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30cff20fcb3f2ffc8f3d0cf733d03c40303333cccc3c7f3d
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 4097879357
noncomputable def c2496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d03f433dccf4f3df3300f100c0c3033330f1
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ccc3f30f00fcfc8ff200cb0320fcbff2
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2496t⟩
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tl.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 7937879357
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1579d500000194e080002950281000001baa740002a0ea9d002a002aec0000014a84c000000006000038003714000ea541c500000003281
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x156014a6430026002957eac6000ac2b002a000d8ec00aa95063b6630000100c156000050f4210000100f0840000403c610000100d8cc0000c2b
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44061570) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2950029400280018000), (unpackWindows 9 3 5 0x331863300054156558cc61184210840000), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44061570) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 16897879357
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f433dccf4f3df3300f100c3c3033330f1
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccc3f30f03fcfc8ff230cbc320fcbff2
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 4417879357
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3203f70fdccf703d0cf4f3dc3c7ccc03c4c0c00c0c30333003d
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3cf0f303c00fc03c30f330cff2300c3f203cb0f2cfcbcc3
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 17217879357
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d0cf4ccc00c3c30f0300f1
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0ffc03f0c8cf20fc8cc3
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 4545879357
noncomputable def c2501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d0cf4c3df0f733d03c4cccf333c3000c0c30f0330f1
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03ccf3ffcbc33f3cc3f2cfcbcfdc3f4cfdc0c8ff2
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2501t⟩
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501tl.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 8385879357
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f100f7c0c00c3c303030ccc
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3333cc3f20cf4cfdf3f4c33
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 17345879357
noncomputable def c2503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0cccf3f0c8cfdf3f43f2f0f40f130f7c0c00c3c30333033d
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2503t⟩
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  decide +kernel
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 21185879357
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03c4c3df0f4ccc00c3c30f033ccc
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cc3f2fcf4cfdf3f7c33
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 773079357
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c31f0c40f13030ccc00c000cc030031
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f338c33f0cc0ce0cf40f20fc8cce
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 776279357
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d3cf703df0f433df0c40f100c0cccf3330f1
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3ffc8cce0fcb3f23fcbcce
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 789079357
noncomputable def c2507tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eb4800028100019cf255000071bc95c002e5cf25b0003e792814000000006000038003814000ede4a05017780bc92c
noncomputable def c2507tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x177e73c6c9002e5e4b6f4177f1bc6c905de5cf1b240000070b9d0000de48a04000679228105de00016340007250b9d
noncomputable def c2507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2507tll c2507tlr
noncomputable def c2507trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbe78de3e0001c914e0aef58005e26002ede378f8157e739cf1bede00173c415780b9cf1055e5ce73c40000065382
noncomputable def c2507trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xae73c7cb002f9e49f0c17d80bc7cb002a5cf1f2c00b80037c3002a5ce78f800ae739e3ebbd6000120c00bb7927c3
noncomputable def c2507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102408887870) c2507trl c2507trr
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108604125) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x339e173ce37802f339c973901739e49bc9678d6f1a00140018000), (unpackWindows 6 3 5 0x17d8017002a0bbeef58000), c2507t⟩
theorem c2507tll_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507tll.values = true := by
  decide +kernel
theorem c2507tlr_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507tlr.values = true := by
  decide +kernel
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2507tll c2507tlr (by decide +kernel) c2507tll_closed c2507tlr_closed
theorem c2507trl_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507trl.values = true := by
  decide +kernel
theorem c2507trr_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507trr.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102408887870) c2507trl c2507trr (by decide +kernel) c2507trl_closed c2507trr_closed
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108604125) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 792279357
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f3383f2333bc333cf7c3d0cf7c3100c0ccc03c7f3d
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
