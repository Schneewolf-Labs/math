import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c110M : Machine 4 := unpackMachine4 746373237
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff300ccffc000ccfc003030c03f03fc30cc
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff8cfe30fbc3ef3fbffdcff4ffdc3f4ff1ffc40fd0ff7c02
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 746373257
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4fccff330f10f30ff0ffc03f000c0c30cfc33cc
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb033f3fbc3e33f8ffef008ffdfff43fd03f70fdcff4c3e
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 746373277
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf33ff00f333f000c0c300fc0ff0
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ff1ffc43f1ff300f1c3c73f1
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c112tll c112tlr
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff83fe33fbcfecff80fe30fbc3efff43fdcff4ffdf00b0fe
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 746373437
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff0f0f03f000c0c30f0c33f0
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7ffc0ff33fc3ff00f1
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdffc40fdc3f7cfd
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfef008c3ef0fbcfe
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 746373457
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f1fff00f10fc73fcffc03fccfc003030c03f03fc0ffc
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333ffbffe33f8c3ef0fbcfefff73fd3ff7cfdc3f4cfd0ff7c02
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 746373477
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4ffcfff30f10ff0ff0ffc03f000c0c30cfc33fc
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb033f3fbc3e33f8ffef008ffdfff43fd03f70fdcff4c3e
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 746373537
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4ffcfff30f10ff0ff0ffc03f000c0c30cfc33fc
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb033f3fbc3e33f8ffef008ffdfff43fd03f70fdcff4c3e
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 746373557
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4ffcfff30f10ff0ff0ffc03f000c0c30cfc33fc
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb033f3fbc3e33f8ffef008ffdfff43fd03f70fdcff4c3e
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 746381217
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3f8c3ec3f7c02f0fbff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 3306389217
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fdc3f4c0203c70f100c0c3000c403d
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f033003c0cf3f0bfc2c3083c2cf08c3e
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 4586389217
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0fd300b0f100c0c3003c40fd
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c03ecf08fc2ff08c3e
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 5866389217
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b0fdf00b0f100c0c3003c40fd
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c0333f0bfc230fb033
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 8426389217
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf88195cad7ee206572b4ab30003ea5dc560032be000000032818afc000fa95f158072ad8dc5601cab617e48000180000000006016648000180015601cab61f15800caf8
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3f6cae7719fbdb2b9dc6015601f6c6b7158000f32001ecae77180558000302000a0001639fb88e55cad000a39572b40f88e55caddee239572b40004ab9796
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3829099224237) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdee201c97580fd81958e6dee200317580f880725d67ee201c9759f158003f4adc56000fd29fbdcab9dc6001f2ae77180fdcab9dc6def72ae7719fb8800c5d6
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aec000e5de2bb00039772acc000120e2bf00004838afc000183f7bd8e558e67c5601f6de80fd8e558e6def606563980078e558e67ef6395639b715807db7a
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2181173958886) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830492929478) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x72a819500e400300018000), (unpackWindows 14 3 5 0x22bf6f7b7ef607ef7b8bf7103e2003f715be2b015655980028000), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3829099224237) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2181173958886) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830492929478) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 9706389217
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdfcc40f1c3c4331ccc4c3100c0c30f0c4f31
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec0cf00fcf08fc2330bcc20f0bfc2
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 12266389217
noncomputable def c124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f083c2cf0bffd0ff73fd3ff7c02
noncomputable def c124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c124tll c124tlr
noncomputable def c124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffb3fe3ffbcfe30fbc3e33f83fe
noncomputable def c124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3ff330ccf3333ccc0cf
noncomputable def c124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c124trl c124trr
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tll_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tll.values = true := by
  decide +kernel
theorem c124tlr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tlr.values = true := by
  decide +kernel
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c124tll c124tlr (by decide +kernel) c124tll_closed c124tlr_closed
theorem c124trl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trl.values = true := by
  decide +kernel
theorem c124trr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trr.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c124trl c124trr (by decide +kernel) c124trl_closed c124trr_closed
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 16106389217
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fdf00b0f100c0c3003c4c3d
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fc0fe3f0bfc230fb0fe
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 17386389217
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ffff0b3c23f08c3ef0080fdc3f40f100c0c30c3c43c2
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 18666389217
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f0bc0233f7cfd0f0b0f103f7c3000c0c3003c70fd
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc33fffb03330fc3fecff8cfe30fbc3ef3f8ffe
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 21226389217
noncomputable def c128tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ffc00f1c3c73f000c0c300fc0ff0
noncomputable def c128tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff103f43fd
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c128tll c128tlr
noncomputable def c128trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbc3e33fbfc20f0b3c23f08c3e
noncomputable def c128trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff033cff8ffefff80ff
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tll.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tlr.values = true := by
  decide +kernel
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trl.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trr.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 22506389217
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdf008ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffcfec0cc0ff30fbc3ecf08fc2ff08cfe
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 23786389217
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ffff0b3c23f08c3ef0080fdc3f40f100c0c30c3c43c2
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 746397237
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf033f008c3e0fcc0fd03c70f1333003030c300cf3330fd
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 746397257
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3300bc0230fbcf3
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 746397277
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033f00b03e30f83f3
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 746397337
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xabb8e8da742aeeda369d16e8d1b46e8015746d35716e880746e82aee000e9d00028e9ac2c000ada6b0b00006b1218000000000601664800018000014d624500558074d5c
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xab70e9a8e32adcda6a38c055807db9b01574d61d28ab30000483015746f6eec0558000302000a0001638ab70e8dec50001890ca04ab30003ea52adcda37b14002eb1258e
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b4d0e9aa6b146d003a6b126d1a3a340018000), (unpackWindows 5 3 5 0x156e015655980028000), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 746397477
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03330fbc3e0fcf0fdc3c40fdf3f003030c0cfc03c7c02
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 746397537
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f4f002003c4fffcffff00ff103ff0f3fcfcff00ff0000c33030fc3f03ffc
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcffffe0fff8fffef00cc33fe3cff8f0fe0c0fbf03efc3fbf3fe
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 746397577
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80fdc3f7c02f3f00f100c0c3033f30f1
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff33ffbffef3f83fecffb033
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1066253237
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f008c3e3f343cdcf37fcd03c40ccc333cf000c0cf000330f1
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1066253257
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f008c3e3f343cdcf37fcdc3c70cc03c7cf000c0cf0033000d
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 1066253277
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc03e30f8c023f37fcdf0083cd03c70f1033003033c3cf0c3333cd
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1066253337
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3334cfcc003c4cccc03c30c0cc30f30fff03f3c0f3f00fcc00030030c033303c3c0030c
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff3f33cfc3f3f3ccfcc33f0ccfc0f30f0f8ff020c0f8fc020ff34f0023cc0bc033
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1066253377
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcd0f34fcd03c43cccf303f10330ff0ffc3cf000c0cf00fc30cc
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cfffec0cf0f3f3fbc3e33fbf020c08f0230f8ffe
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1066253437
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc03c703c30f00fc33c3cf000c0c30f0c003c
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ec0ccfcdff37c02f3343cd03370cd33373cd
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1066253457
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f00f1c3c7cf000c303033c00fc
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f008c3ef0f8fcd30343cdcf37fcd
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1066253477
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fb033ff373cd3f37c02c3c70fc03c7cf000c0cf003f03cd
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1066253537
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc03c40fcc3f03fc0fc0ff000c0cf0f3c3ff0
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0cccfef3f8ffef008c3e0f34fcdff37c3e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1066253557
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c43f13fc40fc00c0cf0f3c30fc
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8c3e3f37fcdf00bc3e
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1066261217
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1003403100c0cf0f3c00f1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0230fbfcd0f373cd3f34c02
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1066269217
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb03330fbfcdf0080fecf370f10f37cf000c0cf003c4fcd
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1066293237
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc4fff1003c4ff0cffc300ff103c30c3f0f0fc3f0f0000c0f0f000fc03f0c
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fef00cc33fe3c3fbf0fe3cffbf0020c0fbf3cd0cf34f3cd3c00bf03e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1066293257
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c403f1ffc333f0c3fc3000f1f3c330f0c33c33f0f0000c0f0f003c303f0c
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fef00ccf03efc008303e0c3f8f3cdfcf3433cd30fc7c3f1ccf34f002
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1066293337
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd03c3000f10cf34fcf0000c00c303c3c0fff0
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3f30cfcf33f0fcc3c3e3f008ff020c0fbc033
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 1066293457
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc7ff3c003c433f103cf03f3c000c0f0f0fc3c0ff3c
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cff03e3c3fbf0fe3c00bf0020cf34f3cdfcf34303e
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 2346317217
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf37f3cdfffc43ff13ffc433cd003c4c3f0f0fc3f0f0000c0f0f000fc00ff1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c0f0ffcffbc0330fc3ff0fe0cffbf03efc008303e3c3f8f3fe
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 3626317217
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf34f002ccf37c3f10cf34f3cdc0fc700f100fc7f0f0000c0f0f0003c4c3f1
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c3f0f33c3fcf0fcfc3fc03303c3c30fe0c0f8f03ecc3fb0f0f
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 4906317217
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb41804ce9977bdd3b3dd9741804ce99400dd3b3dd9000a04ce8b400053b3db906f74ecf7660ccce9d9c0deed3a767036bcce9d9c0001d3a767000000000180015600266620cc800999806ed3a767000000003281
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36bc8133852def73a75738007013385200373a75739d060000ca6cc1800032981bdce9d5ce83320000c0b30653b3a6501560000c09d0653b3a6506d74ece9977b5d3b3a65b4194ece994002800058e
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3506305186405) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x37d9d2cbd9930000483000099d1c5f3067674cf6ded7d9d33dad067674cf62acc000120f3062674cf6ded699d33dad062674cf683334ece1481bb53b3852deed4ece14b6bcd3b385206d699d33d81b5f674cf6
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19984e9d64fdda13a7593d7984e9d64f5e60002593d9987674eb303a0002593d998000964fdda1d9d3acd9982674eb303a1d9d3acf7682674eb3def7d9d2cbc0e82674eb35e6099d3acd7987674eb3
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119712205615) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253919565906) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x13a77b3a2674a76604cc0048000), (unpackWindows 20 3 5 0xdef60dec00dc199daf3bdd81bb33305e61bb400e8000ecc196831d066f6b06d602ac0028000), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3506305186405) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119712205615) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253919565906) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 6186317217
noncomputable def c157tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x9b4973ba318266973ba3188d0973ba3186b048c956f0848959d4e5000148c956608b048c956f000008a93e38424c0092218964c00922180a2c00922180000000060000006090600164c009221884880094e50
noncomputable def c157tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x424ddd162697f2c491484d164ddd162690a2c491484d00024ab181500144912c2d8284491484d00004830a018b055c9573800000030a0184fd5c9573800155c9573896cd5c957386b055c95738000149f0a01
noncomputable def c157tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9138764076856) c157tlll c157tllr
noncomputable def c157tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x964c0000c02164c0000c02424c0000c025b35dd163498519dd17309a519dd173090a2c0000c0283164ab6d050ad64ab6d0567164ab6d057f2e4ab6ccd8d084a77e898d08ea77e898d0a4ab5cfd3519dd17309
noncomputable def c157tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x8b0400942466b046094246964e4ab3432164e4ab3432424e4ab34326b040094246828558c26267f2c00026260a2d58c26260a2c00026260014009160e0014609160e828400026267f2d58c2626
noncomputable def c157tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5368714766) c157tlrl c157tlrr
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10328822866537) c157tll c157tlr
noncomputable def c157trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x8314491832672b55ae9aee671449183265b364aba4ba96cd5c98aae8b055c98aae62b55ae9aee96cc8c98aae84fd59d969e0ad449182a684fc009969e7f2e4ab667600148a96a7e84fc609969e8b048c98aae
noncomputable def c157trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x8d08609444744524ab3a338d080094447848958c282700008961c178488000282700148a4302f4450000120316180001203261800012039ac573b5b4683164ab832626c573b5b468ce573b5b46000158c1203
noncomputable def c157trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7084090032934) c157trll c157trlr
noncomputable def c157trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x7f3a4ab92db0b3a4ab92db673a4ab92db9b495c98caf26695c98caf8d095c98caf00155b69cd78d088c98caf7f38491929326688c98caf0a6049192936b048a478878b048a4788782f049192939b488c98caf
noncomputable def c157trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x84fc8a49d2f84fd5b69d2f851a4ab8527a5184918527351a4ab8527a51a4ab8527351849185276b055b69d178b055b69d17a5195ae770b35195ae770b85195ae770b96cd5b69d1785184918527
noncomputable def c157trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9017899061979) c157trrl c157trrr
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 15109018203) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9553182278214) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0x57248c95ced5ae92ac8a9567449156306090024000), (unpackWindows 28 2 7 0x9b496cd7f2e9468518d4683159c58d0a2c16b0613f8ce42b596ce6b126c5cad62b6122828499a964d093164c28b0014000), c157t⟩
theorem c157tlll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlll.values = true := by
  decide +kernel
theorem c157tllr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tllr.values = true := by
  decide +kernel
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9138764076856) c157tlll c157tllr (by decide +kernel) c157tlll_closed c157tllr_closed
theorem c157tlrl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlrl.values = true := by
  decide +kernel
theorem c157tlrr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlrr.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5368714766) c157tlrl c157tlrr (by decide +kernel) c157tlrl_closed c157tlrr_closed
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10328822866537) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trll.values = true := by
  decide +kernel
theorem c157trlr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trlr.values = true := by
  decide +kernel
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7084090032934) c157trll c157trlr (by decide +kernel) c157trll_closed c157trlr_closed
theorem c157trrl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trrl.values = true := by
  decide +kernel
theorem c157trrr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trrr.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9017899061979) c157trrl c157trrr (by decide +kernel) c157trrl_closed c157trrr_closed
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 15109018203) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9553182278214) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 8746317217
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf002003c433cd0ff34fcf0000c00c303c3c0fff0
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3ccfc3f3f3fcfc0333fc08303e0f0fbcc33
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 10026317217
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc40f130c7c313cc4ff0ffc0cf000c00f0f3c0031
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02f308c02f008f020f34fcd0034c0df037fcd
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333fff8033c0cccfef3f8f3e30fbc3efcf8ffe
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f30f3c3ff0f303fc0fcfcc00fc03c30f
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 11306317217
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10fc43cdf3c0ff000c00f033c3ff0
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef30bfc200f8f020008c02f00bf02
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fff8033c0cfcfe3cfbf3e33f8ffe
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3c3ff0fc33c30fc3cf3f3c03f30f
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 12586317217
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812aeef8be380abbee2f8e02aef196e380055800989800000000600000498918000014624600abba62f8e0
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1571932e98002c98958e000b46256380558000302000a04c64b4055c5f195d01572dc6574002800058e
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51524225) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x98c985c000464c48300012a3120cabbc654c322aee98cb0c8abbbe32c322aefb8cb0c8ab30000483
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5df1b8cb74d77c2632dd35df0f8cb74d77c45f17cb000af8ca8bc002ee32a2f5df004c5f2d77c4b717cb
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73745943) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23029402534) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x465b8ca9b8c9f19263296e317c4098ee2f7c5e98be546464ca31326240048000), (unpackWindows 4 3 5 0x2aee02ac0028000), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51524225) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73745943) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23029402534) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 16426317217
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf37f3f10cf34f3cd003c433f1000c0f0f0fc3c0f3f1
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3f3c3fbf0fefc008303efc0fbc033
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 17706317217
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cfcc0fff00cc303ecc0f80f3f0cf0b33cd3c00800f1000c0f0f00cf3733c2
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 22826317217
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1f3c0ff000c00f033c3ff0
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30bfcdf00bf02f3343cdffc40cd3334fcd
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffefffb033fcf8cfe30fbc3e3cfbcfe
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33fc3cf3f3c0ff33f
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 24106317217
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10fc43cdf3c0ff000c00f033c3ff0
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3f0bfc230f8cc2f00bf02030bcc2
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333fffb0330ccfcfefcf80fe33f8ffe
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33fcfcc03fc0ff33f
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 1066333237
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f008c3e3ff43fdcff7ffd03c4cccf333cf000c0cf0c0330f1
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 1066333257
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cccc0c40f1f3c0c0c00c0c3033c0ccc
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02f008c3ecff4ffd03f70fd0ff7ffd
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1066333277
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf03e30f8c023ff7ffdf0083fd03c70f1333003033c3cf0f3333fd
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1066333337
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c433fd3cf30f0cc3f330ffcc0cc30fff003030fcf0000c0f0f03cfc03f0c
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfcff3f03cfc333f3ccfccf3f00cc303e0f0f8f3023c008fc023fc0bcc33
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1066333357
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f008c3e3ff7f3d0ff7ffd0cf7ccc03c7cf000c0cf03330f3d
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1066333437
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0230f8ffdf3f43fdfff40f133f3cfcf3c0030f0c0cf0f0f0cfd
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1066333457
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0230f8ffd33f7cfd0ff7ffd
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1066333477
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec0cfc023ff7ffd30fbcfc03c7cf000c0cf033f03fd
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1066333537
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffc0fc0cfc00c0cf0f3c3cfc
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfe3ffbffe30fbc3e3ff7ffdf008cfe
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 1066333557
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fb0333ff7ffdf00bcfc03c7cf000c0cf033f03fd
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1066333577
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd03c43fd3ff4cfc00c0cf0f3c3cfc
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefffbcfe30fbc3e33f83fe
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 1066341217
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fb033fff43fd3ff7c0233f40f1f0f7cf000c0cf0f0c7cfd
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 1066349217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc3ef008c3e33f83fd3ff7cf000c0cf003c7ffd
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 12586357217
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39232812af3d6767a0abcb21d9e80000000ca0405580099980000000060000041c918000016724600abca59d9e8
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xabca590d3a000b6725638055b20eca601570b3b298002800058e0156ceceb94055c3b3ae501560000c08002c1c958e
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672348845) c179tll c179tlr
noncomputable def c179trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x179d33acec30000c859c5c002f590b2f5e7404b3b0c00042ce4832af2c85b4e8ab300004830000c83920c0002590717
noncomputable def c179trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x179d7590edb0156ceb215c055c3ac8575e749643b6cabab21d64f016a002593cabaa59d64f2aebd67593c002812c857
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1622763294403) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737918127418) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xc877acea59d642dd6412c842ce641d0eb19d6012cb39307240048000), (unpackWindows 4 3 5 0x2af202ac0028000), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672348845) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trl.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trr.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1622763294403) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737918127418) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 25386357217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0230f83fd3ff7ffd0fc00f100c0cf0f3c03f1
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffffb03333fbcfe3ff83f3
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1066373237
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7fcc03c73ccc3303cc3f3000c3fc3ff00fc003033c3cf0cfc00cc
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333ffbffe33f8c3ef0fbcfefff73fd3ff7ff1cfc4ff10ff7c02
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1066373257
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3f33fcc03c4ff0ffc3cf000c0cf00fc03cc
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03333fbcfe3ffbc0230f8ffd0ff73fdfff7c3e
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 1066373277
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc40f13f33fccc3c43cc3fc3ff00fc003033c3cf0cfc33cc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff83fe33fbcfecff80fe30fbc3efff43fdcff4ffdf00b0fe
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1066373437
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffcf3f03fcfff03f0f0f0cf000c3c30f3c0cfc
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03333fbcfe3ffbc0230f8ffdf3f43fdfff7c3e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1066373457
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03c43f10fc03fc00c0cf0f3c0ffc
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfe3ffbffe30fbc3e3ff7ffdf008cfe
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1066373477
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ffc03c43f10fc03fc00c0cf0f3c0ffc
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f8ffefffbc3efff7c0230f8cfe
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1066373537
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ffc03c43f10fc03fc00c0cf0f3c0ffc
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f8ffefffbc3efff7c0230f8cfe
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 1066373557
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ffc03c43f10fc03fc00c0cf0f3c0ffc
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f8ffefffbc3efff7c0230f8cfe
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1066381217
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff8cfe30fbc3ef3fbffd0ff4ffd03c403033c3cf00fc7c02
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1066389217
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fbf3fd3c00bf002003c433fd000c0f0f0fc3c0f3fd
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
