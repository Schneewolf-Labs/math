import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c394M : Machine 4 := unpackMachine4 16075159217
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf13fc70f1f0c40f133c7cf03fc3c3000c0c3033c3ff0
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f080023ff7ffd0f0bcfd0ff70fdf0f40fd33f73fd
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f0cffcecf38fce00ccccef3380ce003b00ec3383ce
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffc3f0cfff33ccccf3330ff33f
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 16078359217
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf13fc70f1f0c40f133c4ff0ffc0cf000c3c30f3c0c31
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc2033b3c2fff43c23f083fdcff4cfd30f7c3df3f4ffd
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcf330ccf333fcccfceff383ce333bccecf3bc33
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcf3f0cff33ffcfccff
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 16091159217
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ace302055769da6e40000065302055602da6e40000cb1aa500016746a94155d9d69b90000000ca04004cece8985b560000a0400496ce8980000000060000480658980012eb3a2601558003695
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xacece5c7002a5b3971c00abace5c7aada000163c0000ca64830001671920c00a80655c700016759d5800aced3b2e055602d9cd800a96d3b2eaada0016cb800a96ceb2e002aeb4ecb80005a76756
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82633474) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a76b3ac02da769bad32da73b39d6716ce00ca00140018000), (unpackWindows 4 3 5 0x2b55b41558000), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82633474) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 16094359217
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdf3f43fdf0f4ff1ffc4cfd33c7c3103c4cf000c3c303fc3cf1
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff0ccffcef0cc3ce333bcce3f3bc3f
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 16103959217
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd3fc3c3100c3c3033c00f1
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0cc3330f08cfef3fbc3f
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 16107159217
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c0233f7cfd0ff7c3103c4cf000c3c303fc3c3d
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff0cc333f0f8cfef3f8c3f
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 16110359217
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd3fc3c3100c3c3033c00f1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0cc3330f08cfef3fbc3f
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 16119959217
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfd3fc3c3100c3c3033c00f1
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0cc3330f08cfef3fbc3f
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 16123159217
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff43c233f7cfd0ff7c3103c4cf000c3c303fc3c3d
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc33f3f83fe3ff8333
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 16126359217
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfd3fc3c3100c3c3033c00f1
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3330f08cfef3fbc3f
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 17351959217
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f703103c70f1f3c0ff000c3c3033c3ff0
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bc02330bcc2cff4ffd33f7cfd0ff7ffd
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33f33bfce3f0bfc2f038c33
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3ff0fc33fccfff3f
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 17358359217
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff40f1c3c40fdf3c0ff000c0c3033c3ff0
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc230383c2cf08fc2f008cc23ff7ffd300bcc2
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff3333ccff33ff3b033333bcce3f38333
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3ff3ff3cfff3ff0fc33fccff0ff
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 17383959217
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c0233f7cfd0ff7c3103c4cf000c3c303fc3c3d
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffc330ccfcfef0f8cfefff8c3f
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 17390359217
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bcfd0ff7c023fc00f100c3c3033c0cfd
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cccc3ff3fbffef0cfc3f
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 18625559217
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3ff0cc33333fc3fd33f7cfd3fc0030f0c0cf003c43c2
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 21185559257
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f400fd03f3000f1000f430cccc33033f0000c0f0300033003cc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0cffc0f330c0fcf03f00f083033cc3f403fd03ff73033
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 21185559457
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd3ff3ffc03c4cfcf3f0cf000c3c303fc03fc
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0f0bc330ff4ffdfff4333
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 23751959217
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff403c20c3f730fd00ff4003d300f433f0000c0f030003c400fd
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0cffc0f330c0fcf03f03f3830330c33b30ce00f3b3033
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 23783959217
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff43c2f3f43fd3ff40f1f0f4cf000c3c303fc0cfd
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc33f3f83fe3ff8333
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 25025559237
noncomputable def c413tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffc0f3f0000c033f0ccfc3f3f0
noncomputable def c413tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3003ccc0f30c0ccc003000ccc0333c0cc
noncomputable def c413tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c413tlll c413tllr
noncomputable def c413tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f330fcc33f33f3cc0cf3333cc3cf300fcc
noncomputable def c413tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff40ffdc3ff400f1cff30ffccfff3300f1
noncomputable def c413tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c413tlrl c413tlrr
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c413tll c413tlr
noncomputable def c413trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33c0f08c3c2f0f0bfffd0fff73ffd3fff403c2
noncomputable def c413trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcfff3303fcf3f3333ccfcf330fcccff33
noncomputable def c413trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c413trll c413trlr
noncomputable def c413trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cffc33ffccffcfff3f3fcc3ff3cffcffff3
noncomputable def c413trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3ffffcfff03fff0fff33ffc3fff
noncomputable def c413trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259071) c413trrl c413trrr
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c413t⟩
theorem c413tlll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlll.values = true := by
  decide +kernel
theorem c413tllr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tllr.values = true := by
  decide +kernel
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c413tlll c413tllr (by decide +kernel) c413tlll_closed c413tllr_closed
theorem c413tlrl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlrl.values = true := by
  decide +kernel
theorem c413tlrr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlrr.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c413tlrl c413tlrr (by decide +kernel) c413tlrl_closed c413tlrr_closed
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trll.values = true := by
  decide +kernel
theorem c413trlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trlr.values = true := by
  decide +kernel
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c413trll c413trlr (by decide +kernel) c413trll_closed c413trlr_closed
theorem c413trrl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trrl.values = true := by
  decide +kernel
theorem c413trrr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trrr.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259071) c413trrl c413trrr (by decide +kernel) c413trrl_closed c413trrr_closed
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 25025559457
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f1f0f4cfd3fc0cfc00c3c3033c0ffc
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f0f0bc330ccccff
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 705599237
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca053188db7a648c6236de9900048cb7a644c6801b557231a006d55c026236de992348806dbb88d14000e4d1348806dbb84d14000e4500000000180549400006028a9000050c00120196e6009a006555c
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c62dbe634c098b6f98d34c62dbe634e31a0dae8ab026836ba2ad31a0dae8ab0012dbe634c0000ca64834d1401b5d2a345006d74a8c6836df3168a900036a9026836df31531a0db7cc500000194c0800016f9483
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13335717) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6db8cb700da01940018000), (unpackWindows 11 3 5 0x118d131a0134a2a518c531881318d149a280048000), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13335717) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 8385599257
noncomputable def c416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf033f0c333000c00c0cf03fc0c0c
noncomputable def c416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f1cfc4331ff30031c0c7331
noncomputable def c416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c416tll c416tlr
noncomputable def c416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2f3083c23f080c2c3f43fdcff4cc2
noncomputable def c416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cff333cfcf30fcfff3
noncomputable def c416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c416trl c416trr
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tll_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tll.values = true := by
  decide +kernel
theorem c416tlr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tlr.values = true := by
  decide +kernel
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c416tll c416tlr (by decide +kernel) c416tll_closed c416tlr_closed
theorem c416trl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416trl.values = true := by
  decide +kernel
theorem c416trr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416trr.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c416trl c416trr (by decide +kernel) c416trl_closed c416trr_closed
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 9665599257
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300313333ccc3f33c0c3c30ff000c0cf03033f0c
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf703d30f7c3dc3c73f10cc733103c403d
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc20ccfcc20f08fc2cff40c2fcf70fd0ff4cc2
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cf0ffc3c0cf3fcfff333cfcf30fcc30f
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 17345599257
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fdc0f703103c70fd3f30cccf330ff000c0cf0f033fcc
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffff30fccff30cfc33333ccfc2f3083c2ff0bcf3
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 21185599257
noncomputable def c419tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330f0cfc300cc3fc0c0c00c00f033c3c0c
noncomputable def c419tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c43f1cfc73313f33fccc0c40f1
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c419tll c419tlr
noncomputable def c419trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0bcc20f08fc20ff73fd0cf733dc3f4cc2
noncomputable def c419trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fffcc33f3cfc3f303cccf3f3ccff3
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tll.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlr.values = true := by
  decide +kernel
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trl.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trr.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 22465599257
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c7ccc3f33fccf033f0c00c0cf03fc0ccc
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc703d03c70f10fc733d
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccfc2ff08333330bcc2cff4ffdfff43c2
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3ffc33f0fccff3ffccf3f
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 708799277
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4be43bd77964a80003ba902643bd779400000032814bde3bd65b1ef78ef596c000032d76940048cb596c7cb201deac1f25000385c00120196a6000000001805414000060132500038144cb201deac00978ef596c
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bdf7aedf2c097debb7cb4bdf7aedf2def90eeccab02643bb32ad2f90eeccab00137aedf2c0000ca64834be401dd559ef900775567c9401dd908000006530292a0000143932500776420264019555800016bb483
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128440417765) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3b8ef5196a01940018000), (unpackWindows 11 3 5 0xf7c92f9013292a0f7bd2f7812f7c9499280048000), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128440417765) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 715199277
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20aa801385c6b5a004e172ad6801385c555a004e172b0a8000998000000006014ea80009986c2a00026600048065998
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c140000c095580013bd553940000c09ad80013bd50000000ca040000cb3ba5829c004ef56ad80013bd5
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1221277788) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x167748355600001538098006554e0000329920dad8000054e00000194c0a0a7000050e4c14000dc5aad8000054e
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82aa09ddb0ead682776c3555a09ddb0d3050277abb6b60001aaaead80006aab5560001aaadad682776c3
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243852004011) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2956279677698) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xcb3002601940018000), (unpackWindows 12 3 5 0x82aaaac2ad835b002610539556d5ad6b5a98280048000), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1221277788) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243852004011) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2956279677698) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 724799277
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30cf000c0c303cc0ff0
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ce0ccf30e0ff43c2c03b0ce
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 727999277
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c43313cc4ccc00c0cf03fc0fcc
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c33b3ce0ccf30e03083c2c0380ce
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 740799277
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x32cee960b70003aad6b5a000e1500048cb385c0000000ca04004806599882da000e151b058000180000000006016e580001804c16000dc516d68003854
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b5a01d5b0dad680756c3000059dd20d30580756bb82da01d5b0dad8000058e0260019573a0b7000058e6b60000eab400000653025b6000016380000ca6483
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569810561709) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x196601940018000), (unpackWindows 10 3 5 0x1ad82db0026105b9ad6adad82da982c0048000), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569810561709) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 756799277
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330fcf0fe0f0b03ecff8fcc03c4ff000c0cf033303fd
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 759999277
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c4ccc00c0cf03fc0fcc
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fe0ccf0fe0ff43c2c0f83fe
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 1985599297
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4be43cd6fb64a80003ca902643cd6fb400000032817bde3cd6571f250003864000032d6e940978f3595c7cb601e6ac00048cb595c00120196a6000000001805414000060132500038144cb601e6ac12f78f3595c
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7be401e555c09900655574be401e555d2f7e6b77cb00139addf2c097e6b77cb7bdf9addf2d2f90f2cdab92a0000143c0990f2cdab0000329920c00000653024c9401e5909f25007964200005add20def90f2cdab
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128440679405) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c8f35196a01940018000), (unpackWindows 11 3 5 0xf7c92f9013292a0f7bd2f7812f7c9499280048000), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128440679405) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 8385599297
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30cf000c0c303cc0ff0
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3f30ff43c20ccf00f
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 10945599297
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0008fcc03c40fd33c0ff000c0c303cc0ccc
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf0ccc3f33c083c200cc00f
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 16065599297
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f400f1cc0f433cc000c033f00ffc03fcc
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30ffc0f3303ff73ffd00f080ff3
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 21185599297
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30f08333c0fcfcc03c4ff000c0cf033303fd
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 23745599297
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c43fd0308ccc00c0cf03fc0fcc
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff03f3f083330fcc33f
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 8385599437
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f30f083330f3c3fd3ff4cfdfff00f1f3f7ffd
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 9665599437
noncomputable def c435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c4ffcfcf0cfcf3f3ffc
noncomputable def c435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c435tll c435tlr
noncomputable def c435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bffd03083fdfcf4cfdf3f4ffd
noncomputable def c435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf03cc3f3033fccf
noncomputable def c435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c435trl c435trr
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tll_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tll.values = true := by
  decide +kernel
theorem c435tlr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tlr.values = true := by
  decide +kernel
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c435tll c435tlr (by decide +kernel) c435tll_closed c435tlr_closed
theorem c435trl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trl.values = true := by
  decide +kernel
theorem c435trr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trr.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c435trl c435trr (by decide +kernel) c435trl_closed c435trr_closed
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 21185599437
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff43c20fc4cfdf3f4333
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 22465599437
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffffff43c2f3f43fd3ff4333
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 5825599457
noncomputable def c438tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff00c3f03ff0cffc0fff0ccfc0f3f0000c030300cfc3f3f0
noncomputable def c438tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c4fffcffff000f1fcff03ffc0cff333fc3cff33ffc
noncomputable def c438tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c438tlll c438tllr
noncomputable def c438tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff40ffdc3ff4cffdfc3f4f3fd003f700fd3c3f7f3fd
noncomputable def c438tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccfc3c2000cf003300f0b03c2cfff4fffdffff4c3c2
noncomputable def c438tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c438tlrl c438tlrr
noncomputable def c438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c438tll c438tlr
noncomputable def c438trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcc03f3c0fccc3f3cfcccff3333ccfcf330fccfff33
noncomputable def c438trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003ffff30003f000f0ffcf3ff3c3fcccff3f3fccfff3
noncomputable def c438trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c438trll c438trlr
noncomputable def c438trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3f03cf30f3fc3cf0c33f30cfc033cc0cff033c03cf
noncomputable def c438trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3cf3ff3cf03f3fcfcf
noncomputable def c438trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209871) c438trrl c438trrr
noncomputable def c438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c438trl c438trr
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c438t⟩
theorem c438tlll_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tlll.values = true := by
  decide +kernel
theorem c438tllr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tllr.values = true := by
  decide +kernel
theorem c438tll_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c438tlll c438tllr (by decide +kernel) c438tlll_closed c438tllr_closed
theorem c438tlrl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tlrl.values = true := by
  decide +kernel
theorem c438tlrr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tlrr.values = true := by
  decide +kernel
theorem c438tlr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c438tlrl c438tlrr (by decide +kernel) c438tlrl_closed c438tlrr_closed
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c438tll c438tlr (by decide +kernel) c438tll_closed c438tlr_closed
theorem c438trll_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trll.values = true := by
  decide +kernel
theorem c438trlr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trlr.values = true := by
  decide +kernel
theorem c438trl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c438trll c438trlr (by decide +kernel) c438trll_closed c438trlr_closed
theorem c438trrl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trrl.values = true := by
  decide +kernel
theorem c438trrr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trrr.values = true := by
  decide +kernel
theorem c438trr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209871) c438trrl c438trrr (by decide +kernel) c438trrl_closed c438trrr_closed
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c438trl c438trr (by decide +kernel) c438trl_closed c438trr_closed
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 12225599457
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4ffc03c7c3d33c0ff000c0c303cc0cfc
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f30c3cccf0f08033f3f43fdfff4333
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 16065599457
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0f083fdfff4333f0f4ffc03c4ff000c0cf033f3cfd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 18625599457
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f1f0f4cfd3fc0cfc00c3c3033c0ffc
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f0f0bc330ccccff
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 21185599457
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ffc03c43f13fc0cfc00c0cf00fc03fc
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3fffff43c2f3f43fd3ff4333
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 22465599457
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0f083fdfff4333f0f4ffc03c4ff000c0cf033f3cfd
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 25025599457
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc333fff43c20fcfcfd03c7c3d33f003033c0ff03ff03fd
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 708799477
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x32cee962a78003aa96318000df500048cb38dc0000000ca0400480659988a98000df518f50000180000000006014f500001804c54000de514c600037d4
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x329920c0001677483531801d58f98c6007563e026201955398c7800050e4c5401d58fa2a7800050e631e000eaa40000065302531e000143a2a6007563e
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1427942423209) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x196601940018000), (unpackWindows 10 3 5 0x98b18f531f153d8c6298c8a9898a80048000), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427942423209) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 731199477
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0008ffc03c40fd33c0ff000c0c303cc0cfc
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffce00cc3333c3bf0e0038c0ef03bcce
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 756799477
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330fcfcfe0f0bc3efff8ffc03c4ff000c0cf033f03fd
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 763199477
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfffe0ccc3fe33fbcfe3ff83c203c43fd33f003033c0ff03ff3c3e
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 8385599497
noncomputable def c449tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c449tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc0cf0f3cfcf3cfc
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c449tll c449tlr
noncomputable def c449trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30ccff3333cc3c20ff4ffdfff7c33
noncomputable def c449trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ff0f3fcfff3f03fccf
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tll.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlr.values = true := by
  decide +kernel
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trl.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trr.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 9665599497
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d0cc40f130f4cfc00c0cf03fc0ffc
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3c0cff33c3f303083c20ccfc0f
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 16065599497
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f400f1fc0f433fc000c033f00ffc03ffc
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffc0f3303ff7fffd00f080ff3
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 21185599497
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f30f08333f0fcffc03c4ff000c0cf033f03fd
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 22465599497
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4cfc00c0cf03fc0ffc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffc3f33ff43c20ccfc3f
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 772743257
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c43031c0f30c3cc000c700cc30330c00c000c0000c0033003cc
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f400fd3cfc4003dc00f4f0f10cfc430f1003c700f1cc3c733f1
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f38c3cec033830ce00f3b03c230f08c0c20030b00c200f0800ce
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccc3f330cccc0f33c3ccc0333c0ccccfce03f3b0fce0ff38c333
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 2052647297
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303383ce0cccff103c4cf10f3003000300cc30c43c2
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 4612647297
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203c4cf13fc43cc00c000c0330c31
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300380ce0f38333
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 5892647297
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303383ce0cccff103c4cf10f3003000300cc30c43c2
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 8452647297
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003c3ce0ccc30f3fc40f133c40cc00c03300f303c2
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 9732647297
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c30f033c3330f083ce003cff103c4cf100c403003303cc0cc40c2
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 12292647297
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303383ce0cccff103c4cf10f3003000300cc30c43c2
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 14852647297
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f08f3f100f0833f1003c700f1ccfc43031c0f30c3cc0c030003000033000c00f333031
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff0fccc00ffc3cccc03303ccccf330ff3b0fce33f38c0ce0033b00ce03f380033
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 17412647297
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c3303cccf3300c00c303000300cc
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c023308ff1c3c4cf1f3c7ff1
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c462tll c462tlr
noncomputable def c462trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3b3ce3f3b0ce3f08c0e0338cce
noncomputable def c462trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33f03ff03fccccf3300fc33f
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462trl.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462trr.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 18692647297
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f0803c2c0f0b33f1c03c433f1fcfc7f031f0f30303100f30003000033c00cc0f3000f1
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03fc303f003ffcf3303ccf0f333fccf00333ff380033c3f3b00ce3c3380fcef3f38f033
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 21252647297
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f38ff10f0833333c43cc03c43f000c00f003303f1
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 22532647297
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3330f083ce00fccf10fc43cc00c00cc03c4ff1
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 23812647297
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3330f083ce00fccf13fc43cc00c00cc03c40c2
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 772663437
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00dfc3c433f1003c403fcc00c4f0f1f03f0f03c303f3f030000c0f030cc0f030fc
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccc0f330ccccf3ce03f3b33330cf3bc0c200f08f0cd0c33730cd3030b33ce
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 772695437
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38333ff343cd3f343c23334cf13fc7ffc0ff0ffc03c7ccd
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 772703437
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3c20f3bfcdf334fcd030bf0d0c34f0d3034cf13fc400df034ccd
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 772711437
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfce03ccc03c20cfc4f0cd0cc3830fc00ff0c0f0000c3f0303c0f000f1
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 772751437
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f1fc3c403fcf03f030fc003c7303c3c0f0f030000c3c030fc0c0c0fc
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfce03cccf3ce0cf3b33cefcf3803c23c038f0fd0c3f730fdfc3f7f00e
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 772775437
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c20f38cfd03c4cf13fc7cfd
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 772783437
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfffd0f083cef3f43fd0fc4ff133f4ffd
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 772791437
noncomputable def c474tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f000fcc03f0c0fc0c0f3303c000c0f030fc0c0f03c
noncomputable def c474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0cfc733f13cfc400f100ff303fc30ff300f1
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c474tll c474tlr
noncomputable def c474trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cec0f38c3ce0cf38c3c23c3f403c2c0f0803ce
noncomputable def c474trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33c3ccccf330fccf3fcec3f38cfce0ff380f33
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c474t⟩
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tll.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlr.values = true := by
  decide +kernel
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trl.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trr.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 772655457
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc334f3f10c33433f1003c700f1ccfc43031c0ff0c3fc300f00030000f3003c00ff33031
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3333ccc3f3303ccc3fcecff3b0f33c3f38c0ce03f3800cec0f08c3c2c0338cfce
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 5892647477
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f130ff03031003c403fc000c0003c300f303fc
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33b03c230f0b3002ccfc4f3f10c00803c2
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fcecff3b0fce0c33b30ce03f38cfce
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c000fc003c3f3303ccf0f3333ccf3f33
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 9732647477
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff130c40f1cff0031c0c70f1
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec338fc23038f0e33083c23c080c2c30b3c2
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0ccf3330f3b3ce3f38f33
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 18692647477
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccc03f03f3830cecc33b3033cc00800f10cfc403fc000c0c03c3c0c403c2
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 22532647477
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcc0f333c03f30f000c3030ccc33f0
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ff1ffc4cf1cff00f1c3c7cf1
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38f0e3338fc233083c2cf08c0e
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcf333f38333cccc03f
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 2052647497
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00fcc3f03f000c303003c303c
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1f0c40f1c3c7cf1
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c480tll c480tlr
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3f30f333cc0fccccf330c3cc33cf38fce33383c2cf08fc20f38333
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 4612647497
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c43fccff00fc00c003cc0f30fc
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b0020308ff1c3c4cf1f3c7ff1
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c481tll c481tlr
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3f30f333cc0fccccf330c3cc33cf38fce3338fc2c03b0ce0f38333
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 5892647497
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf130ff030313c0c403fc000c0003c300f303fc
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0338c3c20033803c20cfc733f13cfc703c2
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cf3fcec00cccfcecc3380fcec3f383fce
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33cc00f0c33c3f3303ccf0f3333ccf3f33
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 11012647497
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c40fc00c00f00fc03fc
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3ce0f0800e0c38333
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 14852647497
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f13c0c7f031003c4f03c000c0c03cf00f003fc
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffcc0cff03303ccff0ce0c33b30ce3c3380fce
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 17412647497
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c73fcf0c40f103f30fc00c3030c0f03fc
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f3083c2cf0bc02f3c4ff1ffc4cc2
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffce30cc3330f3b3cef038ccef338fce
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3cfff3f33fc33ffcccc3ff0ff33f
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 18692647497
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c2fc0c400f10cfc403fc000c0c03cf00f0f031
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fffc0cc0f333c0fc0fcecc338f0cefc33b3033
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 21252647497
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f3833330fccf13fc43fc00c00fc03c43c2
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192
