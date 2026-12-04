import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1669M : Machine 4 := unpackMachine4 17577113217
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7032f3f43fd3ff7c010307cf000c0cf03007c3d
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbffef0f8cfef3f83f3
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 23977113217
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd30040c100c0cf00fc03c1
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3fe0fc803e03f83f3
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 3625113217
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403d30f40fd30040c100c0cf00fc03c1
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c0fe3ff703200f83fe
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 4905113217
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c0fe3ff703200f83fe
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 6185113217
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd0fc0c0100c00f033c00c1
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c3fec0c803e03f8033
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 8745113217
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x449d73bb5011345ceed400200eb9a50001368c8040005e8b2010008fa2e694044adf45e0011200008040448007590000000006000002e6d18000013bd16400000003201
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89c1d6fa47227145be91c0005173693227145ce3780001d736930008b9de89c0022e6d48e00093bd12b889200003824e22fa2df34044ae77c510008000123889c1d738de
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342312462285) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5cef3bd16fa51733ae745bceb7ae6d7d1603ac0038000), (unpackWindows 4 3 5 0x227002240020000), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342312462285) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 10025113217
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd300430100c0cf00fc00c1
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ff83f3033c03ec0c80f20fc80fe
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 11305113217
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f403fd0fcf4303d0ccf430fd00f043001003040cf0000c030f003fc00fc1
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0033c0ffe03fcc0ccf033f8003e003f803320fff4c03203cc803fe
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 12585113217
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f403fd0fcf4303d0ccf430fd00f043001003040cf0000c030f003fc00fc1
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0033c0f3303fcc0ccf03ff80cfe00ff8003e0fff4c032003f80333
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 16425113217
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff703200f83fe
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 17705113217
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c8ffdfff7cfdf0f4cfd0ff43c1f0040c10fc003033c3cf03004c3d
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f303ffcff3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 21545113217
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff703200f83fe
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 22825113217
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff703200f83fe
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 24105113217
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fec0c83f200f83fe
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 25385113217
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff703200f83fe
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 8809113217
noncomputable def c1684tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c013c040c13cc0cf000c0330ccc0ff0
noncomputable def c1684tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f70fd33f4c3d0f073c13f04f3d
noncomputable def c1684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1684tll c1684tlr
noncomputable def c1684trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33ec3cb3f23ff7032ccc803e
noncomputable def c1684trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3f30ffb3fe0fccff3
noncomputable def c1684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1684trl c1684trr
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1684t⟩
theorem c1684tll_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tll.values = true := by
  decide +kernel
theorem c1684tlr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tlr.values = true := by
  decide +kernel
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1684tll c1684tlr (by decide +kernel) c1684tll_closed c1684tlr_closed
theorem c1684trl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684trl.values = true := by
  decide +kernel
theorem c1684trr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684trr.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1684trl c1684trr (by decide +kernel) c1684trl_closed c1684trr_closed
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 11369113217
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff433fd0c3f4333d0fcf43cfd03f0400c100f040cf0000c030f00c004303d
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf03ff80ff30333c00fe033f80f32300c80332000f803fe
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 21609113217
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff703200f83fe
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 24169113217
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fec0c83f200f83fe
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 3753113217
noncomputable def c1688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403d30f40fd30040c100c0cf00fc03c1
noncomputable def c1688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f30fcc0cf00f80fe3ff70320fc83fe
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tl.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tr.values = true := by
  decide +kernel
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 5033113217
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c0fec0c83f200f83fe
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 6313113217
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd30040c100c0cf00fc03c1
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3003c0cf03f83fe03c83f200f8033
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 8873113217
noncomputable def c1691tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc10c30730c1cc0040ff00c00400c10c3c03f30cfcc33330000c0333003cc330f0
noncomputable def c1691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cfd333f43cfdcc3f73f3d0c3f40cfdcc0f43fc1cff0733c1cf30433c103f07333d
noncomputable def c1691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1691tll c1691tlr
noncomputable def c1691trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccfe33cf8c0fe30cf8c03e00cf80f3e03fcb3ffd300cb33fd30ff433fd0fff4003e
noncomputable def c1691trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf30f3c0fcf3333f3ff33033c03cf03fcc33f3ccfcccffe30ff80ffe00fcc3ff3
noncomputable def c1691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1691trl c1691trr
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1691t⟩
theorem c1691tll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tll.values = true := by
  decide +kernel
theorem c1691tlr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlr.values = true := by
  decide +kernel
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1691tll c1691tlr (by decide +kernel) c1691tll_closed c1691tlr_closed
theorem c1691trl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trl.values = true := by
  decide +kernel
theorem c1691trr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trr.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1691trl c1691trr (by decide +kernel) c1691trl_closed c1691trr_closed
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 10153113217
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd300430100c0cf00fc00c1
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ff83f3033c03ec0c80f20fc80fe
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 11433113217
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd0f3f403fd0fcf4303d0ccf430fd00f043001003040cf0000c030f003fc00fc1
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0033c0ffe03fcc0ccf033f8003e003f80f32300c8033203fc803fe
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 12713113217
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd0cff40fc10c3f43cfd03fc03001000c030f000fc000c1
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0f3303fcc03cf000f803fe300c80cf203fc80ffe
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 16553113217
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fec0c83f200f83fe
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 17833113217
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c8ffdfff7cfdf0f4cfd0ff43c1f0040c10fc003033c3cf03004c3d
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcc0fff3fcffef3f83fe03f803e30fbc3e33fbffe
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 19113113217
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fff70320ff7c3d33f4ffd0f04c010307cf000c0cf00fc0c3d
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc330fcfcfe03f8cfe0ffbc3f
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 21673113217
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fec0c83f200f83fe
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 22953113217
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fec0c83f200f83fe
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 24233113217
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fec0c83f200f83fe
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 25513113217
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fec0c83f200f83fe
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 1257113217
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03200f80c100c0cf030043fd
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 105289297
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff800333c803e0ffb0c13334c0100c300c0307032
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 297289297
noncomputable def c1704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff800333c803e0ffb0c13334c0100c300c0307032
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1704t⟩
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  decide +kernel
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 425289297
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffb3fe00fb03233cb03e33040c1c30700c00c30303004ccd
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 553289297
noncomputable def c1706t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c30f2000f803fe0030430cd000c0c00c0c004c032
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1706t⟩
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706t.values = true := by
  decide +kernel
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 745289297
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3fecff8cf2333703200f80cd03070c1c03003030c000c30070cd
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 809289297
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff803333c803e0ffb0c13334c0100c300c0307032
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 873289297
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc304cc13034c0100c3030c0300c1
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f83fecffb03e30c8cf200f80fe
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 937289297
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdc0c80c100c300c30070c1
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330ccffe00f83fecffbffe
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 1065289297
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc1c3c300c00c303003c0c01
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe00cc0fec3f83fe33c803e3034ccdc0cb03e
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 1129289297
noncomputable def c1712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff803333c803e0ffb0c13334c0100c300c0307032
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1712t⟩
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  decide +kernel
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 297289397
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc03cff803e0ff8003c0cb0c13334c0100c300c0304cf2
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 425289397
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0333c803e0ff80c1333700c00c000c3007032
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 937289397
noncomputable def c1715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33fff8c330ffbcf200f8ffec0c8ccdf334c0100c300c0304cf2
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1715t⟩
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  decide +kernel
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 1065289397
noncomputable def c1716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc0cf0
noncomputable def c1716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30343c1cf04fc103070c1cf30c013c04cc1
noncomputable def c1716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1716tll c1716tlr
noncomputable def c1716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff200fb0f233cb3f23f3703233343cdcf37332
noncomputable def c1716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333c3f83fe0cfb33e03fb3fe
noncomputable def c1716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1716trl c1716trr
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1716t⟩
theorem c1716tll_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tll.values = true := by
  decide +kernel
theorem c1716tlr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tlr.values = true := by
  decide +kernel
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1716tll c1716tlr (by decide +kernel) c1716tll_closed c1716tlr_closed
theorem c1716trl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716trl.values = true := by
  decide +kernel
theorem c1716trr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716trr.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1716trl c1716trr (by decide +kernel) c1716trl_closed c1716trr_closed
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 105289497
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe00fb03233cb03e33040c1c30703c00c30303004ccd
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 233289497
noncomputable def c1718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c0333c803e0ffb0c13334c0100c303c0307032
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1718t⟩
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  decide +kernel
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 297289497
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc03cff803e0ff8003c0cb0c13334c0100c303c0304cf2
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 425289497
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe300c03ec0c8cf20ff80c1c30703c00c003c3004ccd
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 489289497
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c0300fb03233c83fec0370c10034c0100c303c0304ccd
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 553289497
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe300f03e33c803e0ffb0c13334c0100c303c0307032
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 745289497
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cc03ec0c8cf20ff80c1c30703c00c3c303004ccd
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 809289497
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13337c0100c303c30040c1
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccffefff83fe33cbcf200fb3fe
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 873289497
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337032f307c0d33340c1c30703c00c30303004cc1
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe30cc3fecff8ffec0f8cfe33cbcf200fbcfe
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 937289497
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ccdf3340c100c303c30070c1
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfffe30cf3fef3c803e0ff8ffe
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 1129289497
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe33c8ccdc0c803e03340c1c30703c00c003c30070cd
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 1193289497
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc304cc13034c0100c3030c0f00c1
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fe33c803ec0fb0fe
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 425289597
noncomputable def c1729tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf33f000f303cccc0f3000c30300cc30f0
noncomputable def c1729tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34cc13f04c0d3c040c1c3f33fc30070c1
noncomputable def c1729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1729tll c1729tlr
noncomputable def c1729trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8cf2cfc8ff2c0cb332c334ccd3f370f2
noncomputable def c1729trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030f0c3330c3fe0cfb33ec3fb3fe
noncomputable def c1729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1729trl c1729trr
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1729t⟩
theorem c1729tll_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tll.values = true := by
  decide +kernel
theorem c1729tlr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tlr.values = true := by
  decide +kernel
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1729tll c1729tlr (by decide +kernel) c1729tll_closed c1729tlr_closed
theorem c1729trl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729trl.values = true := by
  decide +kernel
theorem c1729trr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729trr.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1729trl c1729trr (by decide +kernel) c1729trl_closed c1729trr_closed
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 1065289597
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f303c03f33f000c30300fc0ff0
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cff0c010304cc1
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1730tll c1730tlr
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3fec3f83fe33cf03e33c803e3f34ccd0f373cdc0c80fe
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 1321313217
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fec03ccf200f83fec304ccd00c0c010307032
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 2601313217
noncomputable def c1732tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ba075d5cd66e8000772d0126001dcb60e81d757359ba00000804000000320100000000600044800020183a000008060e8000772d
noncomputable def c1732tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x803ae698044800759283a0001d64a6e8000759222480000e09d02000038283a156d5cd66e855b5735012756d5cd4002000048e
noncomputable def c1732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19760895797) c1732tll c1732tlr
noncomputable def c1732trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x741cdab6b0893700ebac2741cbab6b089372eadac29ba156d5ae8049d5b56ba9ba075d5ae80499d756ba83a156d5ae9d0700ebac2
noncomputable def c1732trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24dcdab615dd072ead85724dcbab615dd0736ad85724dc000207dd0700eb8570008bab673800236ad9ce741c000207c93700eb857
noncomputable def c1732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 633296575170) c1732trl c1732trr
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261331171002) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x156d4ebab6ad5d5a03ac0038000), (unpackWindows 8 3 5 0x12737420e8126e741c02240020000), c1732t⟩
theorem c1732tll_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tll.values = true := by
  decide +kernel
theorem c1732tlr_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tlr.values = true := by
  decide +kernel
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19760895797) c1732tll c1732tlr (by decide +kernel) c1732tll_closed c1732tlr_closed
theorem c1732trl_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732trl.values = true := by
  decide +kernel
theorem c1732trr_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732trr.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 633296575170) c1732trl c1732trr (by decide +kernel) c1732trl_closed c1732trr_closed
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261331171002) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 3881313217
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f20cf370032300cb00c1000c030010030430cd
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf03ffb0ffe3003c03fe0cfc8003ec00fb03fe
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 5225313217
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00f00f83fecff8ccdc0c80c100c0c01c304cf2
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 5865313217
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c033003c3fe33c803ecff8ccd03370cd030403030c0c01c307032
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 7721313217
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f33c803e0ff80cd3334c0100c0c300307032
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 9001313217
noncomputable def c1737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33c803e0ff8ccd00c0c010307032
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1737t⟩
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  decide +kernel
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 10345313217
noncomputable def c1738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f3fec00f0fe00f80fe0ff8c323337032c30403030040c13034cf2
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1738t⟩
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  decide +kernel
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 10985313217
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003cc033c003c00fe0c3c8003e00ff8c0323033430cd003040030cc0c030010c0343032
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 11625313217
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fcff8c03c0f8cf200f83fe33370c13304c0100c30300307032
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 12265313217
noncomputable def c1741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33c03ccf200f83fe0304ccd00c3c303007032
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1741t⟩
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  decide +kernel
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 14121313217
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fcff803f00fb03233c83fec3370c10334c0100c0c300304ccd
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 15401313217
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fec0fccf200f83fec304ccd00c0c010307032
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 16745313217
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff3fec00f0fe00f80fe0ff8c323337032c30403030040c13034cf2
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 17385313217
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334ccd03070c100c0c303004c0d
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcffb03300ff0fe33c803e03f83fe
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 18025313217
noncomputable def c1746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fcff8c03c0f8cf200f83fe33370c13304c0100c30300307032
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1746t⟩
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  decide +kernel
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 18665313217
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33c0fc3fe33c803ecffb0c13334c0100c3c300307032
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 20521313217
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300fc00ff000f8c0320c3c803fe0c33400c103f0403f0000c030f00c00403cd
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 21801313217
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fec0ff03e33c803e0ff8cc133340c100c0c01c307032
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 23081313217
noncomputable def c1750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33c803e0ff8ccd00c0c010307032
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1750t⟩
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  decide +kernel
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 105329297
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c333c803e0ff80c1333430c00c000c3007032
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 617329297
noncomputable def c1752tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0cc043f01003043001000c0030c03c303c01
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8cf32303c8cc320cf343fcd300c8c332
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1752tll c1752tlr
noncomputable def c1752trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff8003e030f8cff20f3c8c3f20cfc83ff2
noncomputable def c1752trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0cc300f0c0f030000c0c0300c0c00c3
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1752t⟩
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tll.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tlr.values = true := by
  decide +kernel
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trl.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trr.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 745329297
noncomputable def c1753tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c30c30c0c033300c00c30c3300ccc00330000c33030c0cc33330
noncomputable def c1753tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3073cc1033070cc13330700c10c3073001ccc3030010030730c1
noncomputable def c1753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1753tll c1753tlr
noncomputable def c1753trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf8c03e300c830f2cc3c8cccd0f3340ccd0c33730cdc33373ccd
noncomputable def c1753trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33ccccf3c03ccc0f3033ccc3fe300cc03fec0cf8c33ec0ff800f3
noncomputable def c1753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1753trl c1753trr
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1753t⟩
theorem c1753tll_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tll.values = true := by
  decide +kernel
theorem c1753tlr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tlr.values = true := by
  decide +kernel
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1753tll c1753tlr (by decide +kernel) c1753tll_closed c1753tlr_closed
theorem c1753trl_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753trl.values = true := by
  decide +kernel
theorem c1753trr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753trr.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1753trl c1753trr (by decide +kernel) c1753trl_closed c1753trr_closed
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 1257329297
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f333c803e0ff8ccd3f34c0100c030c0307032
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 105329397
noncomputable def c1755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3300c0c3333000c30300cc000c
noncomputable def c1755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334c0d3c34cc13c040c1c304fc1
noncomputable def c1755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1755tll c1755tlr
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00c3feccfb0fecffb03e3fc803e33cb032cccb0f2cfc833e
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1755t⟩
theorem c1755tll_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tll.values = true := by
  decide +kernel
theorem c1755tlr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tlr.values = true := by
  decide +kernel
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1755tll c1755tlr (by decide +kernel) c1755tll_closed c1755tlr_closed
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 169329397
noncomputable def c1756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3010007001300430c00c000cc03330c
noncomputable def c1756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3034f0d3334cc13c040c1c304fc1
noncomputable def c1756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1756tll c1756tlr
noncomputable def c1756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233c83f2cfc80f2c0c8332cccb0f2
noncomputable def c1756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8003c00f0fec0f833eccf83fe
noncomputable def c1756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1756trl c1756trr
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1756t⟩
theorem c1756tll_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tll.values = true := by
  decide +kernel
theorem c1756tlr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tlr.values = true := by
  decide +kernel
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1756tll c1756tlr (by decide +kernel) c1756tll_closed c1756tlr_closed
theorem c1756trl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756trl.values = true := by
  decide +kernel
theorem c1756trr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756trr.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1756trl c1756trr (by decide +kernel) c1756trl_closed c1756trr_closed
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 233329397
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c0430c00c000cc03330c
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8fcd00c8f0d3304fc13034ccd
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3f23fc8cf2ccc80f2c3c83f2
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c3fe0cfb33ec3fb3fe
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 425329397
noncomputable def c1758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3cc000cc03033000c303030c3330
noncomputable def c1758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3f04c0d3c370c13004f010304cc1
noncomputable def c1758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1758tll c1758tlr
noncomputable def c1758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e33cb3f23fcb3323334fcdc0cb0f2
noncomputable def c1758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c3fe0cfb33ec3fb3fe
noncomputable def c1758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1758trl c1758trr
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1758t⟩
theorem c1758tll_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tll.values = true := by
  decide +kernel
theorem c1758tlr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tlr.values = true := by
  decide +kernel
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1758tll c1758tlr (by decide +kernel) c1758tll_closed c1758tlr_closed
theorem c1758trl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758trl.values = true := by
  decide +kernel
theorem c1758trr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758trr.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1758trl c1758trr (by decide +kernel) c1758trl_closed c1758trr_closed
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 489329397
noncomputable def c1759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c000400cc03030c0cc333000c303030c0f30
noncomputable def c1759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d033400dc034c0dc304cc13004f010304fc1
noncomputable def c1759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1759tll c1759tlr
noncomputable def c1759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80f2c3c8cf2c0c83323334fcd00cb332
noncomputable def c1759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3fe000f003ccfb0fe00fb03e0cf83fe
noncomputable def c1759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1759trl c1759trr
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1759t⟩
theorem c1759tll_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tll.values = true := by
  decide +kernel
theorem c1759tlr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tlr.values = true := by
  decide +kernel
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1759tll c1759tlr (by decide +kernel) c1759tll_closed c1759tlr_closed
theorem c1759trl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759trl.values = true := by
  decide +kernel
theorem c1759trr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759trr.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1759trl c1759trr (by decide +kernel) c1759trl_closed c1759trr_closed
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 553329397
noncomputable def c1760tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f01030430c00c000cc03330c
noncomputable def c1760tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c8ccd3f04c0d3c34fcd
noncomputable def c1760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1760tll c1760tlr
noncomputable def c1760trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff200f83f203cb0f233cb3f2
noncomputable def c1760trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c3feccf80fec3fb3fe
noncomputable def c1760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1760trl c1760trr
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1760t⟩
theorem c1760tll_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tll.values = true := by
  decide +kernel
theorem c1760tlr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tlr.values = true := by
  decide +kernel
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1760tll c1760tlr (by decide +kernel) c1760tll_closed c1760tlr_closed
theorem c1760trl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760trl.values = true := by
  decide +kernel
theorem c1760trr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760trr.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1760trl c1760trr (by decide +kernel) c1760trl_closed c1760trr_closed
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 617329397
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc332300c8cc320cf3430cd0f3343fcd0fc043c010cc040f0c000c0030c0c00400c1
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0300ff8003e030f80ffe33fc8c3f20cfc8ccf2303c830f20f3c83ff2
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 745329397
noncomputable def c1762tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c3cc3f30003033000c0c30f0c3330
noncomputable def c1762tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3304fc130340c1cc30c013c070c1
noncomputable def c1762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1762tll c1762tlr
noncomputable def c1762trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3c8cf2cfcb032c334ccd3f37332
noncomputable def c1762trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8033c0cf0fec0f833eccf83fe
noncomputable def c1762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1762trl c1762trr
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1762t⟩
theorem c1762tll_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tll.values = true := by
  decide +kernel
theorem c1762tlr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tlr.values = true := by
  decide +kernel
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1762tll c1762tlr (by decide +kernel) c1762tll_closed c1762tlr_closed
theorem c1762trl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762trl.values = true := by
  decide +kernel
theorem c1762trr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762trr.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1762trl c1762trr (by decide +kernel) c1762trl_closed c1762trr_closed
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 809329397
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3400c10c33433cd0c0043301000c0030c03c303f01
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc003e00ff80ffe0cfc8cff2303c830f230fc83ff2
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 873329397
noncomputable def c1764tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3043c010cc043f0100c300f0c000c0000c030303001
noncomputable def c1764tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c83fcd300c830320c3343ccd0f034330d0fc3433cd
noncomputable def c1764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1764tll c1764tlr
noncomputable def c1764trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8ccf20f3c8c3f20fcc8c0f230cc8333233cc830f2
noncomputable def c1764trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3300ff80ffe000cc00fe0ffc8003e030f80cfe
noncomputable def c1764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1764trl c1764trr
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1764t⟩
theorem c1764tll_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tll.values = true := by
  decide +kernel
theorem c1764tlr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tlr.values = true := by
  decide +kernel
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1764tll c1764tlr (by decide +kernel) c1764tll_closed c1764tlr_closed
theorem c1764trl_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764trl.values = true := by
  decide +kernel
theorem c1764trr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764trr.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1764trl c1764trr (by decide +kernel) c1764trl_closed c1764trr_closed
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 1065329397
noncomputable def c1765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc300cc003300c0c300f0c3c333000c03303cc0cf0
noncomputable def c1765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d03373c13f04c0dc304cc13004f0103043c1
noncomputable def c1765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1765tll c1765tlr
noncomputable def c1765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e33cb3f23fcb032cccb3cd33343cd3f370f2
noncomputable def c1765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330ffb3feccf80fec3f8033
noncomputable def c1765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1765trl c1765trr
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1765t⟩
theorem c1765tll_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tll.values = true := by
  decide +kernel
theorem c1765tlr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tlr.values = true := by
  decide +kernel
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1765tll c1765tlr (by decide +kernel) c1765tll_closed c1765tlr_closed
theorem c1765trl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765trl.values = true := by
  decide +kernel
theorem c1765trr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765trr.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1765trl c1765trr (by decide +kernel) c1765trl_closed c1765trr_closed
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 1129329397
noncomputable def c1766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c03030ccc30f3000c0330ccc000c
noncomputable def c1766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334f0d0334fc103070c13304c0d
noncomputable def c1766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1766tll c1766tlr
noncomputable def c1766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3f23fcb0f23f37032ccc8cf2
noncomputable def c1766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc3fe0cfb33ec3fb3fe
noncomputable def c1766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1766trl c1766trr
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1766t⟩
theorem c1766tll_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tll.values = true := by
  decide +kernel
theorem c1766tlr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tlr.values = true := by
  decide +kernel
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1766tll c1766tlr (by decide +kernel) c1766tll_closed c1766tlr_closed
theorem c1766trl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766trl.values = true := by
  decide +kernel
theorem c1766trr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766trr.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1766trl c1766trr (by decide +kernel) c1766trl_closed c1766trr_closed
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 1193329397
noncomputable def c1767tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c0430c00c000cc03330c
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8fcdc0c8f0d3304fc13034ccd
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1767tll c1767tlr
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc033c0cc3fe03fb0fecff833e00fb03ecfcb0f233c83f23fcb33e
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1767t⟩
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tll.values = true := by
  decide +kernel
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tlr.values = true := by
  decide +kernel
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 1257329397
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc8cc3230cc83fcd0f33433cd300c800c10cc043f010c004003000c300f0c0f00430cd
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3003cc03f303ff80c3e00ff80c330ffc833f233fc83cf20c3c8ccf230fc8003e
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 105329497
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30433c00c3030c0f333c
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f3fe300f03ec0c8cf200f83fe
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 745329497
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334c010304ccd0cf0f3c00c3c30f0f3f3c
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fffbc3333cc3fe33cbcf200f8ffe
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 105329597
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3c34ccd3f070c13304c0d3c0733c300703c00c003c0cf00c1
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c30ffb33ec3fb3fec0f8ff200f8cf2cccb0f2cfc833e
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 169329597
noncomputable def c1772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033c0cc333000c303030c0f30
noncomputable def c1772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3700d303430d3304fc13c040c1c30400d
noncomputable def c1772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1772tll c1772tlr
noncomputable def c1772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f233cb3f23f3703203370cd3337332
noncomputable def c1772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3cff80c3c30f0fec0f833eccf83fe
noncomputable def c1772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1772trl c1772trr
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1772t⟩
theorem c1772tll_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tll.values = true := by
  decide +kernel
theorem c1772tlr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tlr.values = true := by
  decide +kernel
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1772tll c1772tlr (by decide +kernel) c1772tll_closed c1772tlr_closed
theorem c1772trl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trl.values = true := by
  decide +kernel
theorem c1772trr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trr.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1772trl c1772trr (by decide +kernel) c1772trl_closed c1772trr_closed
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 233329597
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3c34ccd3f070c13304c0d3c0733c300703c00c003c0cf00c1
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c30ffb33ec3fb3fec0f8ff200f8cf2cccb0f2cfc833e
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 425329597
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c0f033cccf0f3000c0330ccc003c
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334f0d0334fc103070c13304c0d
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3f23fcb0f23f37032ccc8cf2
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c3fe0cfb33ec3fb3fe
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 489329597
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c300403cc0f033c0cc333000c303030c0f30
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0d0c3730dc304cc1cc04f010304fc1
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f233c83f2c0cb332c334ccd3f340f2
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f3fe030f0c3ccfb0fe00fb03e0cf83fe
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 553329597
noncomputable def c1776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f01030433c00c003cc0f333c
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320cc8ccd3f04c0d3c34fcd
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1776tll c1776tlr
noncomputable def c1776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff200f83f203cb0f233cb3f2
noncomputable def c1776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c3feccf80fec3fb3fe
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1776t⟩
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tll.values = true := by
  decide +kernel
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tlr.values = true := by
  decide +kernel
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776trl.values = true := by
  decide +kernel
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776trr.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 617329597
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc8cc3230cc83fcd0f33433cd300c800c10cc043f010c004003000cf00f3c0f00430cd
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc30300c030303ff80c3e00ff800030ffc833f233fc83cf20c3c8ccf230fc8003e
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 809329597
noncomputable def c1778tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f010c0043c010cc04033c000c0003c030f00f3c
noncomputable def c1778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff343ccd0cf343f0d0c0343c0d0cc3430cd
noncomputable def c1778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1778tll c1778tlr
noncomputable def c1778trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc8ccf20f3c8c0f2330c8c33233cc830f2
noncomputable def c1778trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0ffe003cc0c3e33fc83ff2000f803fe
noncomputable def c1778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1778trl c1778trr
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1778t⟩
theorem c1778tll_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tll.values = true := by
  decide +kernel
theorem c1778tlr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tlr.values = true := by
  decide +kernel
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1778tll c1778tlr (by decide +kernel) c1778tll_closed c1778tlr_closed
theorem c1778trl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778trl.values = true := by
  decide +kernel
theorem c1778trr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778trr.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1778trl c1778trr (by decide +kernel) c1778trl_closed c1778trr_closed
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 873329597
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd300c8f0c1fc30430cd0c0073001000c0033cf0cf000c1
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cfc3fe033ccfcf30ccfbf33ecc3c8003ef00f803fe
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 1065329597
noncomputable def c1780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf03fc00f303c0cf03f0cfc333000c03303cc0ff0
noncomputable def c1780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d03373c13f04c0dc304cc13004f0103043c1
noncomputable def c1780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1780tll c1780tlr
noncomputable def c1780trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e33cb3f23fcb032cccb3cd33343cd3f370f2
noncomputable def c1780trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3feccf80fec3f80f3
noncomputable def c1780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1780trl c1780trr
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1780t⟩
theorem c1780tll_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tll.values = true := by
  decide +kernel
theorem c1780tlr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tlr.values = true := by
  decide +kernel
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1780tll c1780tlr (by decide +kernel) c1780tll_closed c1780tlr_closed
theorem c1780trl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780trl.values = true := by
  decide +kernel
theorem c1780trr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780trr.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1780trl c1780trr (by decide +kernel) c1780trl_closed c1780trr_closed
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 1129329597
noncomputable def c1781tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0433cccf0c013cc003c00c0330ccc303c
noncomputable def c1781tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3034f0d03373c1c304cc10f04fc1
noncomputable def c1781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1781tll c1781tlr
noncomputable def c1781trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8cf2cfc8ff2c0cb3320f373cd3f370f2
noncomputable def c1781trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cff80f3c3cf0fe0cfb33e03f83fe
noncomputable def c1781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1781trl c1781trr
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1781t⟩
theorem c1781tll_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tll.values = true := by
  decide +kernel
theorem c1781tlr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tlr.values = true := by
  decide +kernel
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1781tll c1781tlr (by decide +kernel) c1781tll_closed c1781tlr_closed
theorem c1781trl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781trl.values = true := by
  decide +kernel
theorem c1781trr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781trr.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1781trl c1781trr (by decide +kernel) c1781trl_closed c1781trr_closed
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 1193329597
noncomputable def c1782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c8ccd3f34c0d3304fc13c340c13004f010cf003000f303cccf30c1
noncomputable def c1782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f30ffb33ec3fb3fec0f8ff200f83f2c3c8cf2cfc833e
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1782t⟩
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  decide +kernel
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 1257329597
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc03fe0c3c8003e033cc30cd0f3343001000c0033c00304c032
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 5545353217
noncomputable def c1784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030733000c30300cc0c01
noncomputable def c1784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb032ccc8ccd3f04c0d3c34fcd
noncomputable def c1784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1784tll c1784tlr
noncomputable def c1784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffb33ec3fb03ecfc8ff200f833e
noncomputable def c1784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3c3c3000c303030c00f
noncomputable def c1784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1784trl c1784trr
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1784t⟩
theorem c1784tll_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tll.values = true := by
  decide +kernel
theorem c1784tlr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tlr.values = true := by
  decide +kernel
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1784tll c1784tlr (by decide +kernel) c1784tll_closed c1784tlr_closed
theorem c1784trl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784trl.values = true := by
  decide +kernel
theorem c1784trr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784trr.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1784trl c1784trr (by decide +kernel) c1784trl_closed c1784trr_closed
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 6185353217
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0f04c0d3334c0100c00f00fc00c1
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03cc3f3003c3fe33c803e03f8033
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 7721353217
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c8c3320ff343ccd0cf34c0320030433010fc043001000c00c300f00430cd
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f00ff8003e030f80ffe33fc8c3f20cfc8ccf2303c830f20f3c83ff2
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 9001353217
noncomputable def c1787tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c304c0100c0001c004f01
noncomputable def c1787tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320cc8fcd3034f0d3334032
noncomputable def c1787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1787tll c1787tlr
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3f3fec3f83fe003c33e00fb03ecfcb0f233c83f23fcb33e
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1787t⟩
theorem c1787tll_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tll.values = true := by
  decide +kernel
theorem c1787tlr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tlr.values = true := by
  decide +kernel
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1787tll c1787tlr (by decide +kernel) c1787tll_closed c1787tlr_closed
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 11945353217
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc8cf32300c833cd0ff34cc320c3343f01003043c01000c030010cc043ccd
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f03ff80c3e00ff80c030ffc833f233fc83cf20c3c8ccf230fc8003e
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
