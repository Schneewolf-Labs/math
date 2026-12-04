import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1789M : Machine 4 := unpackMachine4 12585353217
noncomputable def c1789tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03400c100f04300d0f0043301000c000f00c0043f01
noncomputable def c1789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf32300c8cc3230cc833cd0fc3430cd0f3343fcd
noncomputable def c1789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1789tll c1789tlr
noncomputable def c1789trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e33fc83ff2000f8c3f20c3c8ccf20f3c833f2
noncomputable def c1789trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0003c0c0f00c3c0033033f803fe03ff80c33
noncomputable def c1789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1789trl c1789trr
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1789t⟩
theorem c1789tll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tll.values = true := by
  decide +kernel
theorem c1789tlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlr.values = true := by
  decide +kernel
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1789tll c1789tlr (by decide +kernel) c1789tll_closed c1789tlr_closed
theorem c1789trl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trl.values = true := by
  decide +kernel
theorem c1789trr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trr.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1789trl c1789trr (by decide +kernel) c1789trl_closed c1789trr_closed
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 14505353217
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd00f3433cd0c3343f01003043ccd0c00433f00ffc030f0000c00c300f3c03c01
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03c0c033f00ff8003e030f80ffe33fc83cf230fc8cf32300c8cc320c3c83ff2
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 15145353217
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3400cd0c03400c100f04330d0f3c030f0033c03330000c030300fcc03001
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc033f03ccc03fe00ccc003f003f830f2000f803cd033343ccd300c80cfe
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 15337353217
noncomputable def c1792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3430cd0f3343001000c030f00f3c000c1
noncomputable def c1792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc03f303fcc0f330c3c8003e00ff80cf3
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1792t⟩
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  decide +kernel
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 20521353217
noncomputable def c1793tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c10cc043f01003043001000c000f0033c03c01
noncomputable def c1793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc320cf343fcd300c830cd0f034330d0fc343ccd
noncomputable def c1793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1793tll c1793tlr
noncomputable def c1793trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff230fc833f233fc8ccf233cc8c0f20c3c83cf2
noncomputable def c1793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000fc0c3f00cfc03fe030f800fe033f80ffe
noncomputable def c1793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1793trl c1793trr
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1793t⟩
theorem c1793tll_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tll.values = true := by
  decide +kernel
theorem c1793tlr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tlr.values = true := by
  decide +kernel
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1793tll c1793tlr (by decide +kernel) c1793tll_closed c1793tlr_closed
theorem c1793trl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trl.values = true := by
  decide +kernel
theorem c1793trr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trr.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1793trl c1793trr (by decide +kernel) c1793trl_closed c1793trr_closed
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 21801353217
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccb0f23f34f0d33370323f070c13304f0100c0c010304c0d
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f0ffb3fec0fc33eccf803ecfc8ff2c0fb0fe
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 25385353217
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf300cfc003e300c830f200ff80fc10c3343001000c003f0003043ccd
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 105369297
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cffefff83fef3c803ecffb03233f7cfd0304030f030c01c304cf2
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 297369297
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40c100c3c0c30070c1
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fffe000f3fef3c803e0ff8ffe
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 425369297
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30040c103f4c0c00c0c30f0c3c0c
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cffefff803ec0c8cf2f3c83fe
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 489369297
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033ffbffe00f8cf2f3c83fef3f40c133f4c0100c3c0cf007032
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 553369297
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cbc3d33f7cfd30040c100c3c30f030c3d
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3fe3ffbffe03f8cfe33cbcf200fbcfe
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 745369297
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fdf030c0100c0c3030300c1
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefff803ec0c8cf2f3c83fe
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 809369297
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff83fef3c803ecffb03233f7cfd0304030f030c01c304cf2
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 873369297
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3d33f7cfd30040c100c3c30f0330c1
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3fe3ffbffe03fb0fe33cbcf200f83fe
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 937369297
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdc0c80c100c3c0c30070c1
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330ccffe00f83fecffbffe
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 1129369297
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3307cc133f40c100c3c0c30070c1
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffb03e33cbcf200f83fe
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 1193369297
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb0330ffbcf200f8ffec0c8cfdf3f4c0100c3c0c0304cf2
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 105369497
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cc1f304cfd30040c100c3030f0f30c1
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03cff8ffefffb03e33cbcf200f83fe
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 233369497
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc030ffbcf200f8ffec0c8cfdf3f4c0100c3c3c0304cf2
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 297369497
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdc0c80c100c3c3c30070c1
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00cffe00f83fecffbffe
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 425369497
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033ffbffe00f8cf2f3c83fef3f40c133f7c3c00c0c3c3007032
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 489369497
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f4c0100c3c30f0f00c1
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefff803ec0c8cf2f3c83fe
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 553369497
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f7c0100c3c3c30040c1
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefffbc3ef3c803e30f83fe
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 745369497
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffe00f8cf2f3c83fef3f40c133f7c3c00c3c303007032
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 809369497
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffe00f8cf2f3c83fef3f40c133f4c0100c3c3cf007032
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 873369497
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f4c0100c3c30f0f00c1
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8cfe33cbcf200fbcfe
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 937369497
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffbcf200f8ffec0c8cfdf3f4c0100c3c3c0304cf2
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 1129369497
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffbcf200f8ffec0c8cfdf3f4c0100c3c3c0304cf2
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 1193369497
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f4c0100c3c30f0f00c1
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef3c803e33f83fe
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 1321393217
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3307cc133f40c100c303030070c1
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcff8ffefffb03e33cbcf200f83fe
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 2665393217
noncomputable def c1820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc304cc1f304c0100c3030c0040c1
noncomputable def c1820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200cb03203c8ffd33f7cfdcff7ffd
noncomputable def c1820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1820tll c1820tlr
noncomputable def c1820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe00fb03e0ff8ff2f3c83f2cfcbff2
noncomputable def c1820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c03303cccf
noncomputable def c1820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1820trl c1820trr
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tll_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tll.values = true := by
  decide +kernel
theorem c1820tlr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tlr.values = true := by
  decide +kernel
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1820tll c1820tlr (by decide +kernel) c1820tll_closed c1820tlr_closed
theorem c1820trl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820trl.values = true := by
  decide +kernel
theorem c1820trr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820trr.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1820trl c1820trr (by decide +kernel) c1820trl_closed c1820trr_closed
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 3305393217
noncomputable def c1821tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c1c0f4c0100c3c30c0040c1
noncomputable def c1821tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb03203cbffdf3f73fd3ff4032
noncomputable def c1821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1821tll c1821tlr
noncomputable def c1821trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff803e0ff8ff2f3c83f2cfcbff2
noncomputable def c1821trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c33303cccf
noncomputable def c1821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1821trl c1821trr
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1821t⟩
theorem c1821tll_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tll.values = true := by
  decide +kernel
theorem c1821tlr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tlr.values = true := by
  decide +kernel
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1821tll c1821tlr (by decide +kernel) c1821tll_closed c1821tlr_closed
theorem c1821trl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821trl.values = true := by
  decide +kernel
theorem c1821trr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821trr.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1821trl c1821trr (by decide +kernel) c1821trl_closed c1821trr_closed
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 3881393217
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef03c3fef3c803e3ffbcfdc0c80c100c0c0133f4cf2
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 5225393217
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fffec00f3fe00f83fe3ff8cf2f3f7032c30403030040c133f7cf2
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 5545393217
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203f4cfdf3f4c0100c0c30f0c00c1
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003303cffef3c803e0ffbffe
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 5865393217
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03070c100c0c3030040fd
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffffb033303f3fef3c803e0ff8ffe
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 7721393237
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f0ffb3fe00fb03233cb03e33040c1c304c0c00c30303004cfd
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 7721393257
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fdc00cb00c13030430fd300043001000c0300c0cc3000c1
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f3c33f03fe03ffb0ffe000fb003e303c830f20cfc803fe
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 7721393277
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf200f83fe0304cfd00c0c0c3007032
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 7721393337
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fef03f03233c803e30040c100c000c3030cfd
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 7721393377
noncomputable def c1830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf200f83fe0304cfd00c0c0c3007032
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  decide +kernel
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 7721393397
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03ccf200f83fe0304cfd00c0c0c3007032
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 7721393437
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fef03f03233c803e30040c100c3c3030f0cfd
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 7721393457
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefff803e33cbcf20ffbcfd0304cfd300403030f3c3cf007032
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 7721393537
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe3c03c30f20c3f4c032000f8300100304303c000c003f0003f00fc1
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 7721393557
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03ec0c8cf20ff80c103f4c3c00c003c3004cfd
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 9065393217
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7cc130f7c3d03070c100c30303004cc1
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cffefffbc03c0f83fe33cbcf200fb3fe
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 9705393217
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40c100c3c303004c3d
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fffef0cc3fe33cbcf200f8ffe
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 10281393217
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbc3e00f8c3e0ff8cf2f3f703203040303007c0133f7cf2
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 11625393217
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0ff8003003f03233c80c100c0c0133f403e
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 11945393217
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0ff8003003f03233c80c100c0c0133f403e
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 12265393217
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cc03e0ff800fc0c80fd33f4c0100c0c300304cf2
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 14121393217
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbcf200f8ffec0c8cfdf3f4c0100c3c300304cf2
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 15401393217
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbcf200f8ffec0c8cfdf3f7c0100c0c010304cf2
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 16745393217
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc32f0f4cfdf3f70c13304c0100c30300307cc1
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ff3fe3ffbffe33fbcfef3c803ec0f83fe
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 17385393217
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0c80c100c3c303007c3d
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffef0cfcfef3c803e33f83fe
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 18025393217
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcc133f7cfd03070c100c30303004cc1
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffef00c3fef3c803ec0fb3fe
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 18665393217
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffffbc330ffbcf200f8ffec0c8cfdf3f4c0100c3c300304cf2
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 20521393237
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fef0fc03ec0c8cf20ff80c1c304ccc00c300c3004cfd
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 20521393277
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fef0ff03e33c803e0ffb0c133f4c0100c0ccc0307032
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 20521393297
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0c00400c103f0430cc000c030f000fc003cc
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcf03f003fc03fe300c830f2000f8c03f
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 20521393337
noncomputable def c1851tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00433cc0ff30300103c3030cc000c00c3000c303ccc
noncomputable def c1851tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3320fff4c032330c83cfd0fc0400c10c3f433fd
noncomputable def c1851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1851tll c1851tlr
noncomputable def c1851trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f8cff20ffc8003e0f3c8c3f2303c830f2333c833f2
noncomputable def c1851trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff3c3fcfcff3cffcf33f03ff8f03f3f0fcff3f
noncomputable def c1851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1851trl c1851trr
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1851t⟩
theorem c1851tll_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tll.values = true := by
  decide +kernel
theorem c1851tlr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tlr.values = true := by
  decide +kernel
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1851tll c1851tlr (by decide +kernel) c1851tll_closed c1851tlr_closed
theorem c1851trl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851trl.values = true := by
  decide +kernel
theorem c1851trr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851trr.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1851trl c1851trr (by decide +kernel) c1851trl_closed c1851trr_closed
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 20521393377
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc3fecff833e00fb03eccfb0323304cfd03040303330c01c304cf2
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 20521393437
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c010304cfc00c3c30f0f3cfc
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefff803ec0c8cf2f3c83fe
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 20521393477
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f4c0100c0cfcf3f3c01
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefffbc3e33cbcf200f83fe
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 20521393497
noncomputable def c1855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf200f83fe0304cfd00c0cfc3007032
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  decide +kernel
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 20521393537
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc10c3f43ffc0c00400c100ff033fc000c00ff00c3f00ffc
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf03f3c3fcf3ff000f803fe0fff4c0320c3c80ffe
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 20521393557
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc30ff000f8c0320c3c803fe0c3f400c103f0403fc000c030fc0c00403fd
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 20521393577
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf200f83fe0304cfd00c0cfc3007032
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 20521393597
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd0fff400c103f0430fd0cff03ffc000c00ff00c3f03001
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03ff3cffc0fff03ff8f03f0c3c8003e00ff8f0ff
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 21801393217
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c803e0ff8cfd00c0c010307032
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 23145393217
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0cbcc1f0f4cfd03070c100c30303004cc1
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ff3fe3ffbffe33fbcfef3c803ec0f83fe
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 23785393217
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdc0c80c100c3c303007c3d
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef0cc3fe00f8cfef3f8ffe
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 25385393217
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f2000f833fd0fff4c032003040fc1000c00ff00c00430fd
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff03ff80ff33c0fc03ff
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 105409397
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040cc00c00f00fc03cc
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0fe0ff8cf233f4ffdc0c803e
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 169409397
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30303f83fe33c8ffdc0c803e30f40c10f043cc00c00cc3004cfd
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 233409397
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0c0c3f203c8cf200f8cfd3ff4c0100c03cc0307032
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 425409397
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc0300ccc3333f03fc0c3000c30300fc000c
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4fc130f4f3d33043c13c040c1c3073c1
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0f8cf2cfc8ff2c0cb3320ff73fd3ff70f2
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030ffb3feccf80fec3f8003
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 489409397
noncomputable def c1868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3000103330cc0f303f0cfc30f000c00f033c0ff0
noncomputable def c1868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d3f0403dc0f4cc10f040c13004f01c3073c1
noncomputable def c1868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1868tll c1868tlr
noncomputable def c1868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f203cb0f233cb0320cc8ffd0ff73fd00cb332
noncomputable def c1868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c3fecff8303ccf80fe00fb03e0cfb0fe
noncomputable def c1868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1868trl c1868trr
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1868t⟩
theorem c1868tll_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tll.values = true := by
  decide +kernel
theorem c1868tlr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tlr.values = true := by
  decide +kernel
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1868tll c1868tlr (by decide +kernel) c1868tll_closed c1868tlr_closed
theorem c1868trl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868trl.values = true := by
  decide +kernel
theorem c1868trr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868trr.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1868trl c1868trr (by decide +kernel) c1868trl_closed c1868trr_closed
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 553409397
noncomputable def c1869tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f0103043cc00c00ccc3333cc
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c8cfd3f04c3d3cf4ffd
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1869tll c1869tlr
noncomputable def c1869trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff200f83f203cb0f233cb3f2
noncomputable def c1869trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c3feccf80fec3fb3fe
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1869t⟩
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tll.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tlr.values = true := by
  decide +kernel
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869trl.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869trr.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 617409397
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c833fd0c3f43cfd0fff43c010fc040fcc000c003cc0c00400c1
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c0f0300ff80ffe0000c3ff2000f8c3f20c3c83cf233fc80c3e
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 745409397
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30c010304ff000c0cf00fc00cc
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300f80fe0ffb03233f43fd3ff4cf2
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 809409397
noncomputable def c1872tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1f0f303001cc00403cc000c0c0ccf0330c3cc
noncomputable def c1872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c830fdcc3f7f3c1fc30433c13cf07303d
noncomputable def c1872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1872tll c1872tlr
noncomputable def c1872trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff803fe30ff8c0fecc3c8003ef00fbc0fe
noncomputable def c1872trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f333fccc0f33cccccf333fcccc3f33
noncomputable def c1872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c1872trl c1872trr
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1872t⟩
theorem c1872tll_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tll.values = true := by
  decide +kernel
theorem c1872tlr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tlr.values = true := by
  decide +kernel
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1872tll c1872tlr (by decide +kernel) c1872tll_closed c1872tlr_closed
theorem c1872trl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trl.values = true := by
  decide +kernel
theorem c1872trr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trr.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c1872trl c1872trr (by decide +kernel) c1872trl_closed c1872trr_closed
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 873409397
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff833333c8ff200f8cfd3ff4c0100c03cc0307032
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 1065409397
noncomputable def c1874tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff003330cc33c03f000c00f0c3c33f0
noncomputable def c1874tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf73c13f04c3dc304cc13004f0103043c1
noncomputable def c1874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1874tll c1874tlr
noncomputable def c1874trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8cf2cfc8ff2c0cb3320ff73fd3ff70f2
noncomputable def c1874trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1874trl c1874trr
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1874t⟩
theorem c1874tll_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tll.values = true := by
  decide +kernel
theorem c1874tlr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tlr.values = true := by
  decide +kernel
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1874tll c1874tlr (by decide +kernel) c1874tll_closed c1874tlr_closed
theorem c1874trl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874trl.values = true := by
  decide +kernel
theorem c1874trr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874trr.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1874trl c1874trr (by decide +kernel) c1874trl_closed c1874trr_closed
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 1129409397
noncomputable def c1875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c043cccf30c013fc00cc00c03f0cfc30cc
noncomputable def c1875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f4f3d03f73c1c304cc10f04fc1
noncomputable def c1875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1875tll c1875tlr
noncomputable def c1875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8cf2cfc8ff2c0cb3320ff73fd3ff70f2
noncomputable def c1875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1875trl c1875trr
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1875t⟩
theorem c1875tll_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tll.values = true := by
  decide +kernel
theorem c1875tlr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tlr.values = true := by
  decide +kernel
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1875tll c1875tlr (by decide +kernel) c1875tll_closed c1875tlr_closed
theorem c1875trl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875trl.values = true := by
  decide +kernel
theorem c1875trr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875trr.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1875trl c1875trr (by decide +kernel) c1875trl_closed c1875trr_closed
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 1193409397
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c043cc00c00ccc3333cc
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0c8f3d3304fc130f4cfd
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1876tll c1876tlr
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333cccc3fe03fb0fecff833e00fb03ecfcb0f233c83f23fcb33e
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 1257409397
noncomputable def c1877t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff303ccc003e00ff80cf3300c830fd0f3f43001000c003cc0030430f2
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1877t⟩
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  decide +kernel
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 105409597
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c3c0c8cf200f80c133f43fc00c00fc3004ffd
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 169409597
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c130f43fc00c03f003f0c01
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ff8cf20ff4ffdc0c803e
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 233409597
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c300fb03233c80fe33f40c130f43fc00c00fc3004ffd
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 425409597
noncomputable def c1881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fc0cf333c03f03f0cfc333000c03303cc0ff0
noncomputable def c1881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03f73c13f04c3dc304cc13004f0103043c1
noncomputable def c1881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1881tll c1881tlr
noncomputable def c1881trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e33cb3f23fcb032cccb3fd33f43fd3ff70f2
noncomputable def c1881trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c1881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1881trl c1881trr
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1881t⟩
theorem c1881tll_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tll.values = true := by
  decide +kernel
theorem c1881tlr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tlr.values = true := by
  decide +kernel
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1881tll c1881tlr (by decide +kernel) c1881tll_closed c1881tlr_closed
theorem c1881trl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881trl.values = true := by
  decide +kernel
theorem c1881trr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881trr.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1881trl c1881trr (by decide +kernel) c1881trl_closed c1881trr_closed
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 489409597
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c30fc80f233c803e3ff40c133f4c0100c03fc0c07032
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 553409597
noncomputable def c1883tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f0103043fc00c00fcc3f33fc
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320cc8cfd3f04c3d3cf4ffd
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1883tll c1883tlr
noncomputable def c1883trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff200f83f203cb0f233cb3f2
noncomputable def c1883trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3feccf80fec3fb3fe
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1883t⟩
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tll.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tlr.values = true := by
  decide +kernel
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883trl.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883trr.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 617409597
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c833fd0c3f43cfd0fff43c010fc040ffc000c003fc0c00400c1
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303f0c000300ff80ffe0300c3ff2000f8c3f20c3c83cf233fc80c3e
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 809409597
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcf03233c803e0304cfd00c03fc3004ffd
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 1065409597
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0fe0ff8cf23ff703200f8c3d03043c10ff00300fc00fc3004cfd
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 1129409597
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83fe33c8ffdc0c803e30f40c10f043fc00c00fc3004cfd
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 1193409597
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f333c83f200f8cfd3ff4c0100c03fc0307032
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 1257409597
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcf03233c803e0304cfd00c03fc3004ffd
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 1321433297
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f3ccf200f83fe0304cfd00c00cc3007032
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 1321433337
noncomputable def c1891tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3030c033333000c30300cc000c
noncomputable def c1891tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf4cc13c040c1c304fc1
noncomputable def c1891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1891tll c1891tlr
noncomputable def c1891trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff200f8cf2c0cb332c3cb3f2
noncomputable def c1891trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f3feccfb0fe0ff80cf
noncomputable def c1891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1891trl c1891trr
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1891t⟩
theorem c1891tll_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tll.values = true := by
  decide +kernel
theorem c1891tlr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tlr.values = true := by
  decide +kernel
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1891tll c1891tlr (by decide +kernel) c1891tll_closed c1891tlr_closed
theorem c1891trl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trl.values = true := by
  decide +kernel
theorem c1891trr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trr.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1891trl c1891trr (by decide +kernel) c1891trl_closed c1891trr_closed
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 1321433437
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83cfc0c8cf200f8c010304c3c00c3c3003f0cfd
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 1321433497
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70c13304c0100c303003f00c1
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cc0f0f3c3fe33c803ec0fb3fe
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 1321433537
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10ff0c01030403c00c00f00fc00fc
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f83fe033ccf233f4ffdc0c803e
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 2985433217
noncomputable def c1895tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x74e03440100010b000000100400000000000c401000000359403100400042c001380d780000000000000c000000020359403000000000074e0344000042d381380d78
noncomputable def c1895tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x42de7000000135d10b7954e04e024d400046c00001d73d00010b4e0359790400001204e03592d10b79c0004e04c9442de7138138132500000401380d64b442de54001380935
noncomputable def c1895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 301148813144364829) c1895tll c1895tlr
noncomputable def c1895trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x10b7804e0355660000040001cf6cb800001001d380b360042de0000075538000012035940b0e00010b0001d37a04010b100000007020000040000002c3800042c00001cf12
noncomputable def c1895trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x10b7a04e04e0730042de00001381cc00001000074e0730042de01381381cc010b7800005dc570000004e0359404c010b7804e025c570042de813809715c00001000075dc6f
noncomputable def c1895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 4705498758862182) c1895trl c1895trr
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 78065325691741) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 6 0x4e04e00074e00004e04e03598138130138130001d300001380d65081380d01380d000007000000), (unpackWindows 4 4 6 0x42de00010b000004000000), c1895t⟩
theorem c1895tll_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895tll.values = true := by
  decide +kernel
theorem c1895tlr_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895tlr.values = true := by
  decide +kernel
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 301148813144364829) c1895tll c1895tlr (by decide +kernel) c1895tll_closed c1895tlr_closed
theorem c1895trl_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895trl.values = true := by
  decide +kernel
theorem c1895trr_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895trr.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 4705498758862182) c1895trl c1895trr (by decide +kernel) c1895trl_closed c1895trr_closed
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 78065325691741) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 3625433217
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d03f4cfd03043c100c03f0300403d
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c0fec0c8cf200f83fe
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 5225433217
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0ff8003003f03233c80c100c0c0133f403e
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 5545433217
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0ff8003003f03233c80c100c0c0133f403e
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 6185433217
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3fe00f80fe00cf03230f4cfd030403003c0c010f04cf2
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 7849433217
noncomputable def c1900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c1900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320ff73fd3ff70fd30f4f3d03f4cfd
noncomputable def c1900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1900tll c1900tlr
noncomputable def c1900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0f833eccf8ff2c3c8cf2cfc803e
noncomputable def c1900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3cff83c3cf0c0cf
noncomputable def c1900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1900trl c1900trr
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1900t⟩
theorem c1900tll_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tll.values = true := by
  decide +kernel
theorem c1900tlr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tlr.values = true := by
  decide +kernel
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1900tll c1900tlr (by decide +kernel) c1900tll_closed c1900tlr_closed
theorem c1900trl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900trl.values = true := by
  decide +kernel
theorem c1900trr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900trr.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1900trl c1900trr (by decide +kernel) c1900trl_closed c1900trr_closed
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 7913433217
noncomputable def c1901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c1901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c1901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1901tll c1901tlr
noncomputable def c1901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe0cfb33e03f803e33cb3f23fcb03e
noncomputable def c1901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3cff83c3cf0c0cf
noncomputable def c1901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1901trl c1901trr
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1901t⟩
theorem c1901tll_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tll.values = true := by
  decide +kernel
theorem c1901tlr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tlr.values = true := by
  decide +kernel
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1901tll c1901tlr (by decide +kernel) c1901tll_closed c1901tlr_closed
theorem c1901trl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901trl.values = true := by
  decide +kernel
theorem c1901trr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901trr.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1901trl c1901trr (by decide +kernel) c1901trl_closed c1901trr_closed
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 7977433217
noncomputable def c1902tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c1902tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c1902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1902tll c1902tlr
noncomputable def c1902trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f833eccf803e33cb3f23fcb03e
noncomputable def c1902trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3cff83c3cf0c0cf
noncomputable def c1902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1902trl c1902trr
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1902t⟩
theorem c1902tll_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tll.values = true := by
  decide +kernel
theorem c1902tlr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tlr.values = true := by
  decide +kernel
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1902tll c1902tlr (by decide +kernel) c1902tll_closed c1902tlr_closed
theorem c1902trl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902trl.values = true := by
  decide +kernel
theorem c1902trr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902trr.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1902trl c1902trr (by decide +kernel) c1902trl_closed c1902trr_closed
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 8105433217
noncomputable def c1903tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1780c80404580002015fa6000080400000032010117a4e9bc004582ba6f80000000060000036f018000007ae9a400459eba6f8
noncomputable def c1903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1160057da404c8007abd5fb2001eaf4045e9b7e415f27a4e92d57c982ba4b55fa60002a74002274dbad00095d36eb57c99eba4b5
noncomputable def c1903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91542017) c1903tll c1903tlr
noncomputable def c1903trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22fc03bf33800200efcae00080ae96d80021eba5b60008dbc1638045800779222c80000e0bd320000382000800016397e98007792
noncomputable def c1903trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8bf00f5d6722f95d2753c8bf0015d4f000803d759c00069b781322fc001e7588be274d9de22f95d367788be2749d4f
noncomputable def c1903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 601026988502) c1903trl c1903trr
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657271657) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x1eba0575a4eb4db80f5002adbc2ba6a74dae929d240038000), (unpackWindows 6 3 5 0x8bf117c5fa6022c0020000), c1903t⟩
theorem c1903tll_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tll.values = true := by
  decide +kernel
theorem c1903tlr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tlr.values = true := by
  decide +kernel
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91542017) c1903tll c1903tlr (by decide +kernel) c1903tll_closed c1903tlr_closed
theorem c1903trl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trl.values = true := by
  decide +kernel
theorem c1903trr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trr.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 601026988502) c1903trl c1903trr (by decide +kernel) c1903trl_closed c1903trr_closed
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657271657) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 8169433217
noncomputable def c1904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133073013c040c13cc0c0100c0330ccc0301
noncomputable def c1904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cfd3ff70323cf40fd30f433dccf70fd
noncomputable def c1904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1904tll c1904tlr
noncomputable def c1904trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe0ffb03e0cfb33ecfc8ff2c3c8cf20fc803e
noncomputable def c1904trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0f0f3c3030f0c3330cfc3
noncomputable def c1904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1904trl c1904trr
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1904t⟩
theorem c1904tll_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tll.values = true := by
  decide +kernel
theorem c1904tlr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tlr.values = true := by
  decide +kernel
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1904tll c1904tlr (by decide +kernel) c1904tll_closed c1904tlr_closed
theorem c1904trl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904trl.values = true := by
  decide +kernel
theorem c1904trr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904trr.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1904trl c1904trr (by decide +kernel) c1904trl_closed c1904trr_closed
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 8233433217
noncomputable def c1905tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f040c1c304cc13cc0c0100c0330ccc0f01
noncomputable def c1905tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c0c8332ccc8cfd3cf40fdc3f4ffd
noncomputable def c1905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1905tll c1905tlr
noncomputable def c1905trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33ecfc8ff2c3c8cf20fc803e
noncomputable def c1905trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3c30ffb3fe0f0cfc3
noncomputable def c1905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1905trl c1905trr
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1905t⟩
theorem c1905tll_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tll.values = true := by
  decide +kernel
theorem c1905tlr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tlr.values = true := by
  decide +kernel
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1905tll c1905tlr (by decide +kernel) c1905tll_closed c1905tlr_closed
theorem c1905trl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905trl.values = true := by
  decide +kernel
theorem c1905trr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905trr.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1905trl c1905trr (by decide +kernel) c1905trl_closed c1905trr_closed
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 8297433217
noncomputable def c1906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3304fc13c040c1c3073303cc0c3000c30300cc0c01
noncomputable def c1906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb332c3c8cf233f4ffd3cf40fdc3f7032
noncomputable def c1906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1906tll c1906tlr
noncomputable def c1906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0c003c00cc03c3f83fec0f833eccfb3fe
noncomputable def c1906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00f0f0f3c33f0c30f
noncomputable def c1906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1906trl c1906trr
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1906t⟩
theorem c1906tll_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tll.values = true := by
  decide +kernel
theorem c1906tlr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tlr.values = true := by
  decide +kernel
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1906tll c1906tlr (by decide +kernel) c1906tll_closed c1906tlr_closed
theorem c1906trl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906trl.values = true := by
  decide +kernel
theorem c1906trr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906trr.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1906trl c1906trr (by decide +kernel) c1906trl_closed c1906trr_closed
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 8489433217
noncomputable def c1907tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x4de0c40100001770d1004010b000004012e0540000100400000000c4010042dc25c3600010b01770d800000000000c000000353783000000075dc3440010b1d770d80
noncomputable def c1907tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x42c001781c4b81b0001d73d00044970d4d9400115dc353652e05405dc24d4b8151d77093500010970d64b400045dc3592d2e055c25c24d4011b0001d73d
noncomputable def c1907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 202400333829917) c1907tll c1907tlr
noncomputable def c1907trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x41d770b3610b80970d5538b8150001cf120001001cf6cb8000401770b360001000002c38000435378b0e0042dc35381e442c4000007028151000001c08010b0001cf12
noncomputable def c1907trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x10b8001d771bc42e05dc25c5710b800017715c00040075dc6f00001c359444c000070d4de4710b8001cf6d5842e00000155e10b800007557842e025c25c57
noncomputable def c1907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73531413189966) c1907trl c1907trr
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1146763993201) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xd4de1d77005dc7097001d70005dc3535dc34970d5dc2497090001c0000), (unpackWindows 5 3 6 0x42e02e054010b000100000), c1907t⟩
theorem c1907tll_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tll.values = true := by
  decide +kernel
theorem c1907tlr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tlr.values = true := by
  decide +kernel
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 202400333829917) c1907tll c1907tlr (by decide +kernel) c1907tll_closed c1907tlr_closed
theorem c1907trl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907trl.values = true := by
  decide +kernel
theorem c1907trr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907trr.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73531413189966) c1907trl c1907trr (by decide +kernel) c1907trl_closed c1907trr_closed
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1146763993201) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 8745433217
noncomputable def c1908tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32010001778c8040449eba5f8011200008053e9800020100017ee9640044ae3a5f8000000006000002eef18000007ae964004482ba5f8
noncomputable def c1908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1120057da4044e977ebd4fa71d2e3753e9d74b8dd00095d2ee9404c8007ab50001dd2c8053e98000a9d00091d2ee953ec8007ab5
noncomputable def c1908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91533825) c1908tll c1908tlr
noncomputable def c1908trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x87ae92b93e98007692000803b729800202ba4ae000800012380022eef48e0112bbf7da48920000382f4c80000e080448007692
noncomputable def c1908trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x227c03d759c89f6971d4f227c005753c00200f5d67227da5de7d80006977793227c03b733889f00009d6227c001e7580022efdd27
noncomputable def c1908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 637248686) c1908trl c1908trr
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18388836201) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x177edfba3d740ae971d697701ea00574b8aeefae971d2c0038000), (unpackWindows 5 3 5 0x113e4fa602240020000), c1908t⟩
theorem c1908tll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tll.values = true := by
  decide +kernel
theorem c1908tlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlr.values = true := by
  decide +kernel
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91533825) c1908tll c1908tlr (by decide +kernel) c1908tll_closed c1908tlr_closed
theorem c1908trl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trl.values = true := by
  decide +kernel
theorem c1908trr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trr.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 637248686) c1908trl c1908trr (by decide +kernel) c1908trl_closed c1908trr_closed
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18388836201) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 8809433217
noncomputable def c1909tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc13cc0c0100c0330ccc0f01
noncomputable def c1909tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f43fdcff40fd3f04c3d3cf70fd
noncomputable def c1909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1909tll c1909tlr
noncomputable def c1909trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33ecfc8ff2cccb0f233c803e
noncomputable def c1909trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3f30ffb3fe0fccff3
noncomputable def c1909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1909trl c1909trr
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1909t⟩
theorem c1909tll_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tll.values = true := by
  decide +kernel
theorem c1909tlr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tlr.values = true := by
  decide +kernel
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1909tll c1909tlr (by decide +kernel) c1909tll_closed c1909tlr_closed
theorem c1909trl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trl.values = true := by
  decide +kernel
theorem c1909trr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trr.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1909trl c1909trr (by decide +kernel) c1909trl_closed c1909trr_closed
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 8873433217
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0f833eccf8ff233c83f2cfc803e
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff3cff83f3cfcc0cf
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 8937433217
noncomputable def c1911tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c1911tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c1911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1911tll c1911tlr
noncomputable def c1911trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f833eccf803e33cb3f23fcb03e
noncomputable def c1911trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff3cff83f3cfcc0cf
noncomputable def c1911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1911trl c1911trr
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1911t⟩
theorem c1911tll_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tll.values = true := by
  decide +kernel
theorem c1911tlr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tlr.values = true := by
  decide +kernel
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1911tll c1911tlr (by decide +kernel) c1911tll_closed c1911tlr_closed
theorem c1911trl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911trl.values = true := by
  decide +kernel
theorem c1911trr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911trr.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1911trl c1911trr (by decide +kernel) c1911trl_closed c1911trr_closed
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 9001433217
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f3c3f203c8cf200f8cfd3ff430100c0c010307032
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 11945433217
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8cc320f3f433fd0fff43f01003043001000c00c300f00430fd
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00ff80ffe03c0c3ff2000f8c3f20c3c83cf233fc80c3e
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 12585433217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f4333d0fcf430fd0030403c1000c00cf00c004303d
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c0f330033c0ccf033f803fe0c3c8003e003f80333
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1915M : Machine 4 := unpackMachine4 14121433337
noncomputable def c1915tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff303ccc0cf300f0c000c00c3000c3030cc
noncomputable def c1915tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff43cfd0cff400c10f00433010fc0430fd
noncomputable def c1915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1915tll c1915tlr
noncomputable def c1915trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc8ccf20f3c8c0f2330c8c33233cc830f2
noncomputable def c1915trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0ffe00ffc0c3e33fc83ff2000f803fe
noncomputable def c1915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1915trl c1915trr
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1915t⟩
theorem c1915tll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tll.values = true := by
  decide +kernel
theorem c1915tlr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlr.values = true := by
  decide +kernel
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1915tll c1915tlr (by decide +kernel) c1915tll_closed c1915tlr_closed
theorem c1915trl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trl.values = true := by
  decide +kernel
theorem c1915trr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trr.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1915trl c1915trr (by decide +kernel) c1915trl_closed c1915trr_closed
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 14121433437
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30040c133f4cfc00c3c30f0f3cfc
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe33cbcf200f8ffe
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 14121433497
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320304cfdf3f7cfc00c3c3033f0c01
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fc3ff3ffcffef3c803e0ffbffe
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 14121433537
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffc30040c103f0cfc00c03f030f03fc
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03f83fe03fccf233f4ffdc0c803e
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 18025433217
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf200fb03233f7cfd33cb0c13304c0100c30300307cc1
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffc03f0fcffe0ffb3fefff8cff
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 18665433217
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb03233cbcf20304cfd00c3c303007cfd
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffef0cccff
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 20521433217
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0ff80ff00fb03233c80fe33f43c130f4c0100c03f00304ffd
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 21801433217
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03f8cf200f83fe3ff4c3d33f40c100c0c010f07032
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 25385433217
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fc0fe33c803e0ff8ffd30f4cfd03040300fc0c010f07032
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 105505337
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf004330133330c30c303303001330303330300300c30000c030300f0c0030c
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30c33c30c30c003e030f80cc3303c8033230cc8c032003340ccd330c8ccf2
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 105585337
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c10c00400c103304c00c000c0303003cc003cc
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0cc0fe0c30c003e003f4c03200fc80f3e
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 105593337
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304c0103330cc3c04f30c03033000c0c30ccc330c
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc30cfb33e0f0f0f200fb03203f70fdcccb03e
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 9065441377
noncomputable def c1927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30040ccc33030c00c000cc03330c
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0cb0c1cc04f010304cc1
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1927tll c1927tlr
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cfc3033c3c3c30ccc3cf0f33ec0f833ec3cb3323cc80f200f80c3
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1927t⟩
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tll.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tlr.values = true := by
  decide +kernel
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 10345441377
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c3233040c1c304032300730cc33300c00c000c0c30f01
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33ccc3030f0c33f0f03e0cfb0f2ccc8f3200fb33e
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 23145441377
noncomputable def c1929tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf300f0c33c300c0c000c0000c30030cc0c
noncomputable def c1929tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c8c0320c0c800c10c0043c010fc040032
noncomputable def c1929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1929tll c1929tlr
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc3fc3003fc3cc30c30c0cc303f0c0c3e30fc8003e0fcc83c3203cc8cf3200fc800c3
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c1929t⟩
theorem c1929tll_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tll.values = true := by
  decide +kernel
theorem c1929tlr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tlr.values = true := by
  decide +kernel
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1929tll c1929tlr (by decide +kernel) c1929tll_closed c1929tlr_closed
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 9065441477
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c1c0cbf01cc04f010304c01f0040fc00c303cc3f0301
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfcf0cfc3ff0ccc3f30c03e03cb0f230f83c3
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 10345441477
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333203cc8c032cc0c8033203cf03001000c0c03c00cf000c1
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cc0cf0333c03cf000f830c30f3c833f20ffc80cc3
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 24425441477
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80c1c307032c3f0c0100c303c03f3c01
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c330f8cc3f30f3c3
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 105505537
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c10c0343f0133ff0300100304c03c03cf00cf0000c030f00ffc0c3fc
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30ff0c0cfe030f800fe0c30cc3f233fc8c03200f340fcd03cc8003e
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 105585537
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4c0103043c1c0f00fc00c0cf00fc03fc
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe330c3f20ff4ffdc0c803e
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 5225441577
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf000ccc3003f03233c8c0100c303c030403e
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 9065441577
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330c3c30fc80f233c803e0304c010c040fc00c303c0ff3032
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 10345441577
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80ffc0c00400c1003f00cfc000c0c03c03cf003fc
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c0cc300f0c0fc303fc8003e0c3c80cf200fc830c3
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 18025441577
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8cc1f30703230040c100c3030c0f30c1
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff30fc3fc0fbc03330ccff
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 23145441577
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffc03e33c83f2330cc0103040fc00c303c0ff3032
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 169489217
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1c034f0103070c1ccc0f3000c0c300cc0c01
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f03e0cfb33ecccb0f203370cdc0c803e
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 7849505217
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc80cdc33430d003700dcc370c13c040c13cc00300cc33303004cc1
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cfc30f33e030ccc3c0fb0f200fb33230c83323cc833e
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 20649505217
noncomputable def c1942tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc13fc0c0100c03f0cfc0f01
noncomputable def c1942tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370cd33343cd0c3730d003700d3034f0d
noncomputable def c1942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1942tll c1942tlr
noncomputable def c1942trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cfb0f2cfc803e0ccb33200cb03230c8f32
noncomputable def c1942trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fccc33f0c0ffcff80c303fb0fe0ffb0c3
noncomputable def c1942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1942trl c1942trr
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1942t⟩
theorem c1942tll_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tll.values = true := by
  decide +kernel
theorem c1942tlr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tlr.values = true := by
  decide +kernel
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1942tll c1942tlr (by decide +kernel) c1942tll_closed c1942tlr_closed
theorem c1942trl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942trl.values = true := by
  decide +kernel
theorem c1942trr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942trr.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1942trl c1942trr (by decide +kernel) c1942trl_closed c1942trr_closed
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 7849545217
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfd333f7ccfd300f4f0c1fc3040cfdcc007f3300c0073330000c033303ccc000c1
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0c30cf33efccfb30c30ccf8003ef00f8c0323f3f7fcfdcc0cb333e
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 20649545217
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff4fffdfc3f7c03d3c3f40ffd003043001fc004f3f0000c033f0fcfc0c03d
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fcf0c3fcff830c3fc30ff03e0cffb3032300cbc032000f8f3fe
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 169569377
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf4303d00cf40fc10030403c1300f40fcc0333003cc03fc000300c3c00cf0003303001
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c0ffe0c30c0cfe000f800fe00ff803320fff4c03200ff43f3d0c3f43cfd0cff40f32
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 169569397
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d30040c10f040cc00c0cf00fc03cc
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc303f83fe0c0f03233f43fd3ff403e
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 169569577
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40c10f0703d03f03fc00c0cf00fc0c01
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fe0ff8cc3c0c83f233f43fd3ff403e
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 169569597
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40c10f0703d03f03fc00c0cf00fc0c01
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe330f03233f43fd3ff403e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 7849585217
noncomputable def c1949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f040c1c304cc13cc0c0100c0330ccc0f01
noncomputable def c1949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f43fdcff40fd30f733d3cf70fd
noncomputable def c1949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1949tll c1949tlr
noncomputable def c1949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833e0fcb3f2cccb0f233c8ff2
noncomputable def c1949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcf0cfc30f3ccc3c3f83fecff83c3
noncomputable def c1949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1949trl c1949trr
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1949t⟩
theorem c1949tll_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tll.values = true := by
  decide +kernel
theorem c1949tlr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tlr.values = true := by
  decide +kernel
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1949tll c1949tlr (by decide +kernel) c1949tll_closed c1949tlr_closed
theorem c1949trl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949trl.values = true := by
  decide +kernel
theorem c1949trr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949trr.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1949trl c1949trr (by decide +kernel) c1949trl_closed c1949trr_closed
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 20649585217
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3fe330c03ec0c8cf203f8cfdc0f4c3d03040300fc0c010f04ffd
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 7977489217
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd03070c13304f30300433000c0c30ccc0f01
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fc33ccc33f0f00fc0f833ecccb0f200fb33e
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 7977505217
noncomputable def c1952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccb0320cc80cdc304cc1c334f013cc0c010cc0030c0c0c30ccc00c1
noncomputable def c1952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfcc3c0cfc03cfc3003c30fc30f33e030f03ec3c803e0cf8cc3
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1952t⟩
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  decide +kernel
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 7977513217
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f0c0c0c3330c0cdc0c8c0100c0c30030403e
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 7977585217
noncomputable def c1954tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c1ccc0f3000c0c300cc0c01
noncomputable def c1954tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23ff7032cccb0fd30f4f3d03f4cfd
noncomputable def c1954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1954tll c1954tlr
noncomputable def c1954trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff80fec3f83fec0f833ecfc8ff200fb33e
noncomputable def c1954trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00f0f0f3c33f0f30f
noncomputable def c1954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1954trl c1954trr
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1954t⟩
theorem c1954tll_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tll.values = true := by
  decide +kernel
theorem c1954tlr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tlr.values = true := by
  decide +kernel
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1954tll c1954tlr (by decide +kernel) c1954tll_closed c1954tlr_closed
theorem c1954trl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954trl.values = true := by
  decide +kernel
theorem c1954trr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954trr.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1954trl c1954trr (by decide +kernel) c1954trl_closed c1954trr_closed
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 7977593217
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fdc0c8cc103070c103f4f30300433000c0c30ccc0f01
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f00fcf0cfc3cc3f33e330f03ec3c803e0cf83c3
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 10537441217
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32c3c8332c0c8c32cccb0c13304f0100c0c010304032
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c30f003f00fcc3f0c3330f33ec0f833e030cfc3
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 14377489217
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33043cc10030430c1cc30733300c0040330000c330300ccc33001
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c3300fc033e30cf830c3300c8003e303340ccd33334c03e
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 14377513217
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80cdc3340c100c0c3030070c1
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc300fc0c30c0f3033c0f0c3
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 14377577217
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030070c1
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fe330c03e03f70fdc0c80fe
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 20777505217
noncomputable def c1960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304ff03004f0133c03f000c00f0c3c33f0
noncomputable def c1960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320cc83cdcf34fcd3034f0d0f073c13f04ccd
noncomputable def c1960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1960tll c1960tlr
noncomputable def c1960trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecffb33e03fb0fe00fb03e3ccb0f2cfc833e
noncomputable def c1960trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff33f03ff0ff00ff03fc30ccc33f0c33f
noncomputable def c1960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1960trl c1960trr
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1960t⟩
theorem c1960tll_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tll.values = true := by
  decide +kernel
theorem c1960tlr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tlr.values = true := by
  decide +kernel
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1960tll c1960tlr (by decide +kernel) c1960tll_closed c1960tlr_closed
theorem c1960trl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960trl.values = true := by
  decide +kernel
theorem c1960trr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960trr.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1960trl c1960trr (by decide +kernel) c1960trl_closed c1960trr_closed
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 20777513217
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cb3f23f37032ccc8ccd0f34c0dcf04fc13c373cd
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1961tll c1961tlr
noncomputable def c1961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c30c0f3033c0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c1961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f0f0f3c33f0c33f
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961trl.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961trr.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 20777585217
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd30040c100c0cf00fc03c1
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0f03f03fc3fe0fc803e03f8cc3
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 20777593217
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0f03f03fc3fec0c803e03f8cc3
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 23337441217
noncomputable def c1964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff330c3c3c0fccf20fc80c100c0c01c0c803e
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1964t⟩
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  decide +kernel
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 425505237
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe330cc0dc0c803e30040c100c00f00c303c1
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 425553237
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc30c010304c0c00c303003c030c
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0f80fef00f0320f073c130f403e
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 425585237
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe330cc3dc0c803e30040c100c00f00c303c1
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 425441257
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc3c0c803e30040300c300c1
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 425585277
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3303f830c3000f8c032003c80f3e0cf0400c103304030c000c00f300c007303d
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 425441297
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c100c30c30c000c0033030cc03001
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c00c3c030c30c3300f8033ecf304c032000f8c33e
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 425441337
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c833010fc0400c103c303001000c00c3000c303c01
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0c0c3e0c30c3cc330fc8cff233cc8c0f2333c8003e
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 425441357
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c10330400c10f0073c010c3043001cc004030c000c0033030c300c01
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c330cf830c30330c003e300f80332cf304c03230cc8033e
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 1705441377
noncomputable def c1973tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x8520c401000000003100400004480c40110b71f7d2617042dc1df4985c10b70f7d26170010b0000040100469f4985110011a1d26144400468f49851100000521483000000000000c000000611203000001001d260b042dc48f4985c
noncomputable def c1973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x42dc1d2617460001148522c3800001d2611120001000002c38b7177df48c6110b1000001c08000461120b0e2dc5c77d23184b71700748c612dc5d23d23184b7173d260c510042d85217124b7171d260c512dc5df4983144b7173df48c61
noncomputable def c1973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1147989679137) c1973tll c1973tlr
noncomputable def c1973trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1c5cc7df48f627173077d23d89c5cc3df48f627173001d23d89c5cc3df7df4a71731f7df7d29c5cc48f48f627173123df7d29c5cc7d23df4a7173001df7d29c5cc1d23df4a10b71f4985d19c5cc0001df4a71730f48f7d29c5cc1df7df4a
noncomputable def c1973trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xb7177df7d2332dc5c77df48ccb7173df7d2332dc5c01df48ccb7173d23d2332dc5df48f48ccb71748f7d23300011261168bc010b0001d213000018521484c42dc498517860042cf49845c8010b7d261172000012611200cb7171d23d233
noncomputable def c1973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18413330794) c1973trl c1973trr
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73513686144838) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0x185217df7cf7df1df7d23df0077df4983d26074984985148527df48f7d21df4923d20074926117d23cf48f1d23d84480001c0000), (unpackWindows 5 3 6 0x42dc2dc5c010b000100000), c1973t⟩
theorem c1973tll_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tll.values = true := by
  decide +kernel
theorem c1973tlr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tlr.values = true := by
  decide +kernel
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1147989679137) c1973tll c1973tlr (by decide +kernel) c1973tll_closed c1973tlr_closed
theorem c1973trl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trl.values = true := by
  decide +kernel
theorem c1973trr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trr.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18413330794) c1973trl c1973trr (by decide +kernel) c1973trl_closed c1973trr_closed
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73513686144838) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 4265441377
noncomputable def c1974tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf40c804000760320122f1bdc293004580002010000000c80404b1f70a4c22f07dc293000053b01800000000060000051e8180000803c28b004b6f70a4c
noncomputable def c1974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x94ec16380001e1479222c80000e08002000058e000947a16397899f7065125a7bdc194578980f065101170a7710496980f065125a67dc1945789ef70651
noncomputable def c1974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18726059041) c1974tll c1974tlr
noncomputable def c1974trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc4d9bdef7080026e14edab4d87def70b1361f7bdc2b4d9bdef70b1360007dc2b4d803ef7088bc6e149be22f078526f804b6e149beb4d8001f70b13600fbdc2
noncomputable def c1974trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25a7bdee0cd789ef7b8335e2603ee0cc9699f7b8335e267dee0cc000429d81300090a3ecbc000428f40322f078527d88bc6e149f60116001e04c96980fb833
noncomputable def c1974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18771691490) c1974trl c1974trr
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20164200894) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x214eef7b3ef603ef70a1e14a761bdc0fb800f0851f47a00038000), (unpackWindows 7 3 5 0x45e004b2f1325a6022c0020000), c1974t⟩
theorem c1974tll_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tll.values = true := by
  decide +kernel
theorem c1974tlr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tlr.values = true := by
  decide +kernel
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18726059041) c1974tll c1974tlr (by decide +kernel) c1974tll_closed c1974tlr_closed
theorem c1974trl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974trl.values = true := by
  decide +kernel
theorem c1974trr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974trr.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18771691490) c1974trl c1974trr (by decide +kernel) c1974trl_closed c1974trr_closed
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20164200894) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 5545441377
noncomputable def c1975tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x11203100400004520c4010042c00001004011a1d23a15800469f48e856000000000c40110b7077d2615001221df4982c00489f7d260b00000611483000000000000c000000611203000001001d260b042dc7df49854
noncomputable def c1975tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x461148b0e0000074984448000400000b0e0001123a189a442c4000007020001184482c38b71500748c612dc5477d23184488b7df49c391222c01d270e4488b1df49c390042d26117124b7157df48c61
noncomputable def c1975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1147989679137) c1975tll c1975tlr
noncomputable def c1975trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x11f498462800004984480300488748e2e1a22dc7df7df4a0042df49845c801227d238b8688b7077df7d2a22dc0077df4a7153077df7d2a22dc0001df4a10b71f4985519c54c0001df4a7153001df7d29c54c7df7df4a
noncomputable def c1975trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x488b1df7d2731222df7df49cc46967df48e6311a5801d2398c46961df48e631222c01df49ccb7157df7d233004687498591cb7150077d233000012611484c000449845a2f2dc5477df48cc011a7d261647
noncomputable def c1975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1146756387347) c1975trl c1975trr
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73513149273414) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1f7df1df7c01df7d26074987df4877d26114801d249845f48e1d23984480001c0000), (unpackWindows 8 3 6 0x48842dc00468b7151222c010b000100000), c1975t⟩
theorem c1975tll_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tll.values = true := by
  decide +kernel
theorem c1975tlr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tlr.values = true := by
  decide +kernel
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1147989679137) c1975tll c1975tlr (by decide +kernel) c1975tll_closed c1975tlr_closed
theorem c1975trl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975trl.values = true := by
  decide +kernel
theorem c1975trr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975trr.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1146756387347) c1975trl c1975trr (by decide +kernel) c1975trl_closed c1975trr_closed
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73513149273414) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 8105441377
noncomputable def c1976tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1140c804000470f20122fddecad5004580002010000000c8048bd1fb2b5422fc7ecad500005a38790000000006000005a28180000803cacb08bd77b2b54
noncomputable def c1976tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25a2858e0000795a248045cad1f6122c80000e08002000058e5faa7ec99657aaf7b26595eaa03c99657ea80f26595eaa7ec99657eaf7b2659
noncomputable def c1976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18734718241) c1976tll c1976tlr
noncomputable def c1976trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d561fbdecad559def7b2b55600fdecaf55803f7b2b5561fbdeca22fdd95ab1b5560007eca22f4795ab188bf1e56ac622f5d95ab1bd560007eca
noncomputable def c1976trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17aaf7bd9335fabdef64cd7ea80fd9335eaa7ef64cd7ea9fbd9330116001e44c0024ad1c2f0117d95a3a8045f6568fa00012b4500d7aa80fd933
noncomputable def c1976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4215099088586) c1976trl c1976trr
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 631473598) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x77bd3f7a03f6d1c76563caddec8fd900f295a368a00038000), (unpackWindows 7 3 5 0x45f88bd2fd55eaa022c0020000), c1976t⟩
theorem c1976tll_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tll.values = true := by
  decide +kernel
theorem c1976tlr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tlr.values = true := by
  decide +kernel
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18734718241) c1976tll c1976tlr (by decide +kernel) c1976tll_closed c1976tlr_closed
theorem c1976trl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trl.values = true := by
  decide +kernel
theorem c1976trr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trr.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4215099088586) c1976trl c1976trr (by decide +kernel) c1976trl_closed c1976trr_closed
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 631473598) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 10665441377
noncomputable def c1977tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x313e6f70a4cc4f87dc293393e1f70a4c22f1bdc293000200f0a2c0000000060000051e8180000167a06008bc1f70a4c
noncomputable def c1977tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27c99f706515e2603c19467c980f06515e267dc1944045c28fc210116000080400000032010000f40c804045becfc21
noncomputable def c1977tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3933770025548) c1977tlll c1977tllr
noncomputable def c1977tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x259e858e22c80000e08002000058e000947a1639789becfe599f27bdc1945789c28fe599f270a3f9667c9becfe59
noncomputable def c1977tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8bc51f69be22f1b8526fb13e6e149bee4f9b8526fb13e1e149be000147d9e4800059f679222f078526fb93e1e149be
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31541138) c1977tlrl c1977tlrr
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617574692433) c1977tll c1977tlr
noncomputable def c1977trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31361f7bdc2e4d8001f70b13600fbdc2e4d803ef70b93e59f69bee4f947da6f88bc59f69bec4f967da6fb1360007dc2
noncomputable def c1977trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27c9d1f67f25e27b851fca7c9ee147f25e2747d9fc8045d1f67e2c4d9bdef70b9366f7bdc20117b851f88045d9f67e2
noncomputable def c1977trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3931538701762) c1977trll c1977trlr
noncomputable def c1977trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17899f7b8330008fb3ecbd78980fb8339f2603ee0cc04580078139f2767d9fc8000428f4030000fb3d00c002428fb2f
noncomputable def c1977trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe4f8fb3ed3c8bc3ecfb4fc4f8fb3ed3f13e428fb4f5e27bdee0ce7c9ef7b83322f10a3ed3f93e428fb4f
noncomputable def c1977trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2734182348851) c1977trrl c1977trrr
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617552173042) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3383983303102) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xdef67dec07dd9f6a3edb850f0a6f703ee003c1f67c28fb3d147a00038000), (unpackWindows 8 3 5 0xe4f989f08bc4f935e26022c0020000), c1977t⟩
theorem c1977tlll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlll.values = true := by
  decide +kernel
theorem c1977tllr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tllr.values = true := by
  decide +kernel
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3933770025548) c1977tlll c1977tllr (by decide +kernel) c1977tlll_closed c1977tllr_closed
theorem c1977tlrl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlrl.values = true := by
  decide +kernel
theorem c1977tlrr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlrr.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31541138) c1977tlrl c1977tlrr (by decide +kernel) c1977tlrl_closed c1977tlrr_closed
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617574692433) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trll.values = true := by
  decide +kernel
theorem c1977trlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trlr.values = true := by
  decide +kernel
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3931538701762) c1977trll c1977trlr (by decide +kernel) c1977trll_closed c1977trlr_closed
theorem c1977trrl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trrl.values = true := by
  decide +kernel
theorem c1977trrr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trrr.values = true := by
  decide +kernel
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2734182348851) c1977trrl c1977trrr (by decide +kernel) c1977trrl_closed c1977trrr_closed
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617552173042) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3383983303102) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 11945441377
noncomputable def c1978tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32010000f40c8048bc6f70a4c22f1ddc29300458000201000803c28b00023fb0a2c0000000060000051e81800000fb406008bc1f70a4c
noncomputable def c1978tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x251e858e0008fb41639789bfb065122c80000e08002000058e5e267dc1945789ef7065101170a3f084045d1f6c415e2603c1945789f770651
noncomputable def c1978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94384641) c1978tll c1978tlr
noncomputable def c1978trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31363fbbdc2c4d947f770b1361f7bdc2c4d9bdef70b136777bdc222f1d8526fb1360007dc20001d851e488bc1e149be22f1b8526fb13600fbdc2
noncomputable def c1978trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1789bfbb833011747f618d7899f7b8335e27bdee0cd789f77b833000147da04c002428fb2f0117b851f88000428f4030116001e04d78980fb833
noncomputable def c1978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600291475162) c1978trl c1978trr
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31541138) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xa3fafeefbbdef7b3ef603ee8fb7614dc287851fd87770dee07dc1f6800f0851f47a00038000), (unpackWindows 5 3 5 0x11785e26022c0020000), c1978t⟩
theorem c1978tll_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tll.values = true := by
  decide +kernel
theorem c1978tlr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tlr.values = true := by
  decide +kernel
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94384641) c1978tll c1978tlr (by decide +kernel) c1978tll_closed c1978tlr_closed
theorem c1978trl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978trl.values = true := by
  decide +kernel
theorem c1978trr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978trr.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600291475162) c1978trl c1978trr (by decide +kernel) c1978trl_closed c1978trr_closed
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31541138) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 14505441377
noncomputable def c1979tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x112031004010b49845c210042c0000100442dc7df4985c0001123d2621000000000c40110b7077d26170011b3d2614440046df498511000040074982c0000000000c000000611203000046c7498511042dc3df4985c
noncomputable def c1979tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3d26111210b7074985d18000461120b0e10b1000001c08000400000b0e0000074984448b7171df48c612dc5cf7d23184b71700748c6100484f498314401217d260c512dc5d23d23184b7177df48c61
noncomputable def c1979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1241734581329) c1979tll c1979tlr
noncomputable def c1979trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1213077d23d88484c3df48f621213001d23d89c5cc3df7df4a71731f7df7d28484c48f48f627173123df7d29c5cc7d23df4a7173001df7d29c5cc1d23df4a10b71f4985d19c5cc0001df4a71730f48f7d29c5cc1df7df4a
noncomputable def c1979trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb7173df7d2332dc5df7df48ccb71748f7d23300485f48f48ccb7170077d2332dc5c77df48cc000449845b2f00484748f48cc00004984480300011261485b8010b7d2611720042c0007484c01213d23d233
noncomputable def c1979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 79493367893858) c1979trl c1979trr
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73513686144838) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x7df7cf7df1df7d23df0077df4983d26074987df48f7d21df4923d20074926117d23cf48f1d23d84480001c0000), (unpackWindows 6 3 6 0x48442dc2dc5c010b000100000), c1979t⟩
theorem c1979tll_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tll.values = true := by
  decide +kernel
theorem c1979tlr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tlr.values = true := by
  decide +kernel
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1241734581329) c1979tll c1979tlr (by decide +kernel) c1979tll_closed c1979tlr_closed
theorem c1979trl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979trl.values = true := by
  decide +kernel
theorem c1979trr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979trr.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 79493367893858) c1979trl c1979trr (by decide +kernel) c1979trl_closed c1979trr_closed
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73513686144838) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1980M : Machine 4 := unpackMachine4 17065441377
noncomputable def c1980tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x45c28fc2125e603c194400000032010009bdc29d004580002010000f40c8048bc1f70a4c012fbdc293000200f0a2c0000000060000051e8180012e7dc29308bc6f70a4c
noncomputable def c1980tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b851e4804b9e149be0008000163800251e858e00007851e49789ef70651013bbdc194404e9f7065125e67dc19457899f7065125e7bdc19448b20000382
noncomputable def c1980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617458824785) c1980tll c1980tlr
noncomputable def c1980trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31366f7bdc22759bdef7089d61f7bdc2bcd87def70b1361f7bdc2bcd9bdef70af3600fbdc2c4d803ef70af360007dc2012fb8526f88bc6e149bec4d8001f7089d600fbdc2
noncomputable def c1980trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5e27bdee0cc04eef7b8335e267dee0cc04e9f7b83325e7bdee0cc97980fb8335e2603ee0cc04580078130117b851f88000428f40300090a3eebc9799f7b833
noncomputable def c1980tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 652299998) c1980trl c1980trr
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600253221310) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdef67dec07dee143c29bdc0fb800f0851f47a00038000), (unpackWindows 8 3 5 0x13a45e004baf1325e6022c0020000), c1980t⟩
theorem c1980tll_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980tll.values = true := by
  decide +kernel
theorem c1980tlr_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980tlr.values = true := by
  decide +kernel
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617458824785) c1980tll c1980tlr (by decide +kernel) c1980tll_closed c1980tlr_closed
theorem c1980trl_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980trl.values = true := by
  decide +kernel
theorem c1980trr_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980trr.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 652299998) c1980trl c1980trr (by decide +kernel) c1980trl_closed c1980trr_closed
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600253221310) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 18345441377
noncomputable def c1981tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x10b49845c212dc5401d2318400000000c4010001127d26230010b00000401000011203100442dc7df498540046c748e817000040074982c0000000000c0000006112030010b7077d26150011b7d23a05c
noncomputable def c1981tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1233077d27ce848cc49f49f3a000007498444800007d2611121233001d27ce842c4000007020001000002c3801231d238c812dc5527d23184b7157df48c610048df48e3204000461120b0e
noncomputable def c1981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 201301324762209) c1981tll c1981tlr
noncomputable def c1981trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x498448030042c0007484c000448e8236e7153127df7d29c54c7df7df4a0042df49845c9c54c1d27df4a71531f49f7d29c54c0001df4a10b707498551842dc7d2615467153001df7d29c54c1df7df4a
noncomputable def c1981trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x11b5d27d2398c46d77df48e630046df4985d1c46d700748e6311b5c77d2398cb71549f7d2332dc55f7df48cc01237d27d2332dc5401df48cc01231d27d2332dc5477df48cc011b1d261747
noncomputable def c1981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18413280047) c1981trl c1981trr
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 80043123711802) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x7df7d27df1df7df49f1d27c01df7d26074987df4927d21df4801d249845f48e1d23984480001c0000), (unpackWindows 7 3 6 0x12310b70011b2dc54010b000100000), c1981t⟩
theorem c1981tll_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tll.values = true := by
  decide +kernel
theorem c1981tlr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tlr.values = true := by
  decide +kernel
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 201301324762209) c1981tll c1981tlr (by decide +kernel) c1981tll_closed c1981tlr_closed
theorem c1981trl_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981trl.values = true := by
  decide +kernel
theorem c1981trr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981trr.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18413280047) c1981trl c1981trr (by decide +kernel) c1981trl_closed c1981trr_closed
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 80043123711802) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 425441397
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3230cc83f0100304c0320c0043c01000c0030c03c303301
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0c0c030c30c3cc333fc8003e303c8ccf230fc80c3e
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 425513437
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0400c103cf030010f00433f00ffc030f0000c00c300f3c0033c
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30c3fc3030f80f030c30cc3f233fc8cc3203f34c03233cc8003e
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 425585437
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303dcc3f40cc10cf043fc100cf03001000c00f300c3c000c1
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c303f0cc0fe30ff8cffe03fc8003eccff73ffd300c80f3e
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 425441457
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e330ccc1c0c803e30040c100c033cccf30c1
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 1705441477
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070fc3007c013cf3f3c00c033cccf00fc
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30f8cc333cbcf200fbcc3
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 5545441477
noncomputable def c1987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf000ccc3003f03233c8c0100c033c030403e
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  decide +kernel
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 11945441477
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc830f200304c032330c830010f004033c000c00c3003cf03f01
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0c30c3cc30ff0c003e030f8cff230fc833f20ffc80f03
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 14505441477
noncomputable def c1989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0c01f007f3c00c033c3cf0cfc
noncomputable def c1989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff30c3ff3fffc3e33cbcf200f8cc3
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1989t⟩
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tl.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tr.values = true := by
  decide +kernel
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 18345441477
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c8c0103070320cf0f3c00c0c3cf0f3f3c
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff30fc3f00fbc03330ccff
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 425441497
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc3c0c803e30040300cf00c1
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 425505537
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc343f0d0030403c10c03430010cc04033c000c00cf003cf03f01
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0c00fe033f830c333fc8003e303c8ccf230fc80c3e
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 425585537
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfe0c30c003e0ccf4c032003f800c100f04033c000c00cf00c004303d
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 425441557
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc10030430c1cc3043001000c0033c30cf33001
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30cc33e0c30cc03ecf304c032000f8033e
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 425497577
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5f2e03c99957cbb2b266501172cc78848be1e4cd5d22f9593357404580002010000000c80400200f2cac0000000060000066281800008cacb2b00004503201
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116001e44c045c99593b22dc7932ba88b7564caea00012cc500c000565989222f87966f18002662858e22c80000e08002000058e000079662488be5659bc6
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18733442929) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15964f2cc995656403ca598d64c3c9998a00038000), (unpackWindows 4 3 5 0x22f8022c0020000), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18733442929) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 425529577
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x175d70000d53d5d75c00003cb606d70001cf2d0000112031004010d000004010000000031004010d49d4602181b3c00077d21b5cf0000191c0001001d274d00000751203000000000000c0175cf000003005d75400002c3206d50001cb7c
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x12751200c010d0001d2136d75c000b5d5843601d275b465d75c000b5d58d81b0072d75600000749d4448000400000d0e00011d4483438d81b00748f753606c01df54f5b5d700000f6510d1000001c0a06d70006573e
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481409999361341) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1d27401d249d45d4480001c0000), (unpackWindows 8 3 6 0x10d80d81b81b5db5d75d75c010d000100000), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481409999361341) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 425553577
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17ac80fc6cd5eaa03c1b7400000032010000f40c804045c2efd215eaa03f26d17ac80fc9b4000000006000005de8180000803c2eb00458000201
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd65a001f9cc00042ef4030116001e04f5568007e4322f4785eaf88bd1f93cd6000800016380025de858e0000785de488bd1f93ce6
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597537325954) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3f0f0b80f085df77a00038000), (unpackWindows 6 3 5 0x8bd2f595eaa022c0020000), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597537325954) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 425577577
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16eb80f2ad522dc7957b74045cb71f215bae03caad4045cabd739011600008040000003201000000006000006e28180000803cb6b00004503201
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4b714030116001e44c8bf1e5bcc622dc7936fd88b71e55bf6000800016380026e2858e5fb203c9bb4045c9bd77922c80000e080001e5b892
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 601058762469) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3cb679540794b713c9bb8a00038000), (unpackWindows 5 3 5 0x117e22dc022c0020000), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 601058762469) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 425585577
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17ac80f09cd0000f40c804045c2efd215eb203c26d40458000201000000006000005de8180000803c2eb00000003201
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45800781322f478373588bd1e13ce600010bbd00c0001e1779222c80000e08002000058e000977a16388bd1e17abe
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626317194973) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf0b80f085df77a00038000), (unpackWindows 4 3 5 0x22f4022c0020000), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626317194973) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 425441597
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc10f30400c10c30730c130cf03001000c0033000cf33001
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f30c30330c3cc300cf8c33e300c8003e300f830c3
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 489449217
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf070c13304c0100c303003c00c1
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f03e03fb032303430dcc3403e
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 489489217
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c800c100c340f0d0f0043301000c00c300c0043f01
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0c0c3e0c30c3cc330fc8cff233cc8c0f2333c8003e
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 489505217
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c8c33233cc80c3203c34c032330c800c103c043f0100c0400300c0043c010cc04030d
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc30cf0c0fc30f30c00c30c30c03c3000f80ff233fc803f2033c8ccf230fc80c3e
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 489513217
noncomputable def c2004tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc04330103c043c01000c000010c0040301
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8cc3230cc8c03200c340f0d000c80c32
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2004tll c2004tlr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf80ff233fc803f2303c80cf2333c8c3f2
noncomputable def c2004trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c33c303f0c3cc30300c00c30c30c03c3
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2004t⟩
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tll.values = true := by
  decide +kernel
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlr.values = true := by
  decide +kernel
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trl.values = true := by
  decide +kernel
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trr.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 489529477
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3007c010304cfc00c0cf0f3c3cfc
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc300fbc3e330fffdfcf43fd3ff7032
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 489569377
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4333d0030403c10c0f4300100c0400cc000c00cf0033300f01
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c0fc3033f830c30330c0ff2000f80cf200cc800f200fc800fe
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 489569397
noncomputable def c2007tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc004c01cf330cc0f300013fc03f0cfc30f000c00f033c00cc
noncomputable def c2007tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4f3d30f403dc0f433dcf04cc10f040c1cc04f01c304fc1
noncomputable def c2007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2007tll c2007tlr
noncomputable def c2007trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f833ecfcb0f20fc803ecccb0320cc8ffd0ff73fd00c80f2
noncomputable def c2007trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0c303cc0c3fe03fb0fecff8f03
noncomputable def c2007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2007trl c2007trr
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2007t⟩
theorem c2007tll_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tll.values = true := by
  decide +kernel
theorem c2007tlr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tlr.values = true := by
  decide +kernel
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2007tll c2007tlr (by decide +kernel) c2007tll_closed c2007tlr_closed
theorem c2007trl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007trl.values = true := by
  decide +kernel
theorem c2007trr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007trr.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2007trl c2007trr (by decide +kernel) c2007trl_closed c2007trr_closed
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 489569577
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d03c0400c100f040cfc000c00cf0003f03001
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3003f80cfe0c30c0ff20ccf4c03200fc8003e
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 489569597
noncomputable def c2009tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff0ff003f30fc33c03f000c00f0c3c33f0
noncomputable def c2009tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf43c1cf04fc103070c10c073013c04cc1
noncomputable def c2009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c2009tll c2009tlr
noncomputable def c2009trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb33203cb0f2cff4ffd3cf4cfd0ff7032
noncomputable def c2009trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f3fe330c3c303fb0fec0f833eccf83fe
noncomputable def c2009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2009trl c2009trr
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2009t⟩
theorem c2009tll_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tll.values = true := by
  decide +kernel
theorem c2009tlr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tlr.values = true := by
  decide +kernel
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c2009tll c2009tlr (by decide +kernel) c2009tll_closed c2009tlr_closed
theorem c2009trl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009trl.values = true := by
  decide +kernel
theorem c2009trr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009trr.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2009trl c2009trr (by decide +kernel) c2009trl_closed c2009trr_closed
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 489585217
noncomputable def c2010t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0c003e00fc80ff20c30c033d300c80f01000c03001003040cf2
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2010t⟩
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 2) c2010t.values = true := by
  decide +kernel
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 489593217
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c0cc300f0c003e00fc80ff20c30c00f200cf4c03203c0400300c0040301003040cf2
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 2) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 553441217
noncomputable def c2012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e330c03ec0f833ec304cc100c0c010307032
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2012t⟩
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  decide +kernel
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 1897449217
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf070c13304c0100c303003c00c1
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3ccc30c3f03e303703200f80fe
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 1897473217
noncomputable def c2014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f300c0fec00ccc3c0c83c13034c0100c00f0030403e
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2014t⟩
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  decide +kernel
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 1897553217
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0100c303003c00c1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f330cc0f0c3c0fec0c803ec0fbc03
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 3177441217
noncomputable def c2016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f00f8cc303040303007032
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2016t⟩
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  decide +kernel
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 8297441217
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33233cc800c1300c8cc320f0043301000c00c300c0043f01
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3cc30cf0c3fc3000f80c3e333c8c3f233fc830c3
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 9577441217
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc8c0f230cc8cc3200cc80f320030433010fc040c01000c030010f004c032
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f0cf0c0cc30f30c3fc300c0c00030300c003e30fc8cff2030f830c3
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 10857441217
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2333c8c332030c8cc3233cc83f01003043c01000c030010cc04c032
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c33c30c30c3cc30ff0c0c0300c0c0c3e33fc8003e0000c00c3
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 14697505217
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc8cc3230cc80fcd0030403cd300c833010c0043c010cfc000300c3c03cf00ffc03f01
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc3fc300cfc3cc30c30c0cc30cf0c0c03030f8000333fc8c0f2333c8c3f2000f80303
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 14697585217
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c8cf3203ff400c100ff4c0320f0043ff00c0043cf0000c030f00cfc03f01
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0fc30c30c3cc30ff0c00030300c003e03fc8cff2030f80f03
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 14697593217
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c803fd0fc0400c103ff43ff00c0043cf0000c030f00cfc03c01
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0fc30c30c3cc30ff0c00030300c003e30fc8cff2030f80f03
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 15977441217
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc03ec0f8cc3c304cc100c0c010307032
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 17257449217
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c803ef03703233cb0c13304c0100c30300307cc1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfc3ffcffc33fccfccc333fbcfef30cf3f
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 21097457217
noncomputable def c2025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c133043c103073013c070c13004001c0070f000c00f033c0301
noncomputable def c2025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb032cf34ccd0f34fcd033730d3c34c0d003700d0c370cd
noncomputable def c2025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2025tll c2025tlr
noncomputable def c2025trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8003c3fb33e03f83fec0fb3f200fb0f2ccc80f20fc833e
noncomputable def c2025trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff3c33f0f03f330c0c3c30f303300c3033c0c3c3
noncomputable def c2025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c2025trl c2025trr
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2025t⟩
theorem c2025tll_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tll.values = true := by
  decide +kernel
theorem c2025tlr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tlr.values = true := by
  decide +kernel
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2025tll c2025tlr (by decide +kernel) c2025tll_closed c2025tlr_closed
theorem c2025trl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trl.values = true := by
  decide +kernel
theorem c2025trr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trr.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c2025trl c2025trr (by decide +kernel) c2025trl_closed c2025trr_closed
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 21097465217
noncomputable def c2026tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f010304cf000c00f0c3c0c01
noncomputable def c2026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f34c0d0f073c13f04f0d
noncomputable def c2026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2026tll c2026tlr
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcfc30cff3fec3f83fe330f33ec0f833ecfcb032cccb0f200f80fe
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2026t⟩
theorem c2026tll_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tll.values = true := by
  decide +kernel
theorem c2026tlr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tlr.values = true := by
  decide +kernel
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2026tll c2026tlr (by decide +kernel) c2026tll_closed c2026tlr_closed
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 21097473217
noncomputable def c2027tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c2027tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3cb3cd3f370323c34ccdcf04fc130343cd
noncomputable def c2027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2027tll c2027tlr
noncomputable def c2027trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03cffb003300c0fec3f833e00fb03eccf83fe
noncomputable def c2027trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f330f3c33f0c33f
noncomputable def c2027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c2027trl c2027trr
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2027t⟩
theorem c2027tll_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tll.values = true := by
  decide +kernel
theorem c2027tlr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tlr.values = true := by
  decide +kernel
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2027tll c2027tlr (by decide +kernel) c2027tll_closed c2027tlr_closed
theorem c2027trl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027trl.values = true := by
  decide +kernel
theorem c2027trr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027trr.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c2027trl c2027trr (by decide +kernel) c2027trl_closed c2027trr_closed
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 21097497217
noncomputable def c2028tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33043c103073013c070c13004001c0070f000c00f033c0301
noncomputable def c2028tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83323f343cdcf340323c3430dcc3700d3f0400d3034ccd
noncomputable def c2028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2028tll c2028tlr
noncomputable def c2028trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0030ff80fec3fb3fe0cf803ec0f83f203cb0f2cfcb33e
noncomputable def c2028trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcf0cfc3c0ff0c3330cf030c0f303030c3c3
noncomputable def c2028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c2028trl c2028trr
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2028t⟩
theorem c2028tll_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tll.values = true := by
  decide +kernel
theorem c2028tlr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tlr.values = true := by
  decide +kernel
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2028tll c2028tlr (by decide +kernel) c2028tll_closed c2028tlr_closed
theorem c2028trl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028trl.values = true := by
  decide +kernel
theorem c2028trr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028trr.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c2028trl c2028trr (by decide +kernel) c2028trl_closed c2028trr_closed
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 21097505217
noncomputable def c2029tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c2029tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f323f370320cc8ccd0f34c0dcf04fc13c373cd
noncomputable def c2029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2029tll c2029tlr
noncomputable def c2029trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030ffb3fe000f33e03fb03ecfc803e0cfb0fe
noncomputable def c2029trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0fc33fccfccc33f0c0c3cc0cf03c30c03f
noncomputable def c2029tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2029trl c2029trr
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2029t⟩
theorem c2029tll_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tll.values = true := by
  decide +kernel
theorem c2029tlr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tlr.values = true := by
  decide +kernel
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2029tll c2029tlr (by decide +kernel) c2029tll_closed c2029tlr_closed
theorem c2029trl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trl.values = true := by
  decide +kernel
theorem c2029trr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trr.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2029trl c2029trr (by decide +kernel) c2029trl_closed c2029trr_closed
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 21097513217
noncomputable def c2030tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc133c0c0100c00f0c3c0f01
noncomputable def c2030tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8fcdc0cb33233343cd3f04c0d3c373cd
noncomputable def c2030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2030tll c2030tlr
noncomputable def c2030trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3fecff8003ccf80fe00fb03e0cfb0fe
noncomputable def c2030trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfccc30c0f3033c0cfc3
noncomputable def c2030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c2030trl c2030trr
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2030t⟩
theorem c2030tll_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tll.values = true := by
  decide +kernel
theorem c2030tlr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tlr.values = true := by
  decide +kernel
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2030tll c2030tlr (by decide +kernel) c2030tll_closed c2030tlr_closed
theorem c2030trl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030trl.values = true := by
  decide +kernel
theorem c2030trr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030trr.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c2030trl c2030trr (by decide +kernel) c2030trl_closed c2030trr_closed
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 21097537217
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c5203bb35571480eecd58a72001ece62989dd54b522e277552d48bc8007b390000000c8040458000201cda6000080629c9dd56d8000000006000001dd569022f27755b600003aad201
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4e6c03bab3d79b00eeacfcda6001dc4c0021dd55b60116001dc4c00200eeaaf4e6c000267ad32000038200080001638045baad8e54c52eab6395714baad8e522c80000e0979b000099e
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657242325) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3baa03b80038000), (unpackWindows 12 3 5 0x22f314e579b2736cda645c6298808b5c5298a40020000), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657242325) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 21097577217
noncomputable def c2032tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304cf000c00f0c3c0c01
noncomputable def c2032tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4f3dcf04fc130f40fd
noncomputable def c2032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2032tll c2032tlr
noncomputable def c2032trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf803ec0fb0f23ff7032cccb3f2
noncomputable def c2032trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcfc30cff3fe03fb0fe0ff8cc3
noncomputable def c2032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2032trl c2032trr
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2032t⟩
theorem c2032tll_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tll.values = true := by
  decide +kernel
theorem c2032tlr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tlr.values = true := by
  decide +kernel
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2032tll c2032tlr (by decide +kernel) c2032tll_closed c2032tlr_closed
theorem c2032trl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032trl.values = true := by
  decide +kernel
theorem c2032trr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032trr.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2032trl c2032trr (by decide +kernel) c2032trl_closed c2032trr_closed
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 21097585217
noncomputable def c2033tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c2033tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f23ff7032ccc8cfd0ff4c3dcf04fc13cf73fd
noncomputable def c2033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2033tll c2033tlr
noncomputable def c2033trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030ffb3fe000f33e03fb03e3fc803e0cfb0fe
noncomputable def c2033trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc33fccff3c33f0ccc3cc0cf030f0c03f
noncomputable def c2033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2033trl c2033trr
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2033t⟩
theorem c2033tll_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tll.values = true := by
  decide +kernel
theorem c2033tlr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tlr.values = true := by
  decide +kernel
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2033tll c2033tlr (by decide +kernel) c2033tll_closed c2033tlr_closed
theorem c2033trl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033trl.values = true := by
  decide +kernel
theorem c2033trr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033trr.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2033trl c2033trr (by decide +kernel) c2033trl_closed c2033trr_closed
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 21097593217
noncomputable def c2034tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cb3f23ff7032ccc8cfd0ff4c3dcf04fc13cf73fd
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2034tll c2034tlr
noncomputable def c2034trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f303000f003300f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2034trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0ff3c3330c3c33f0c33f
noncomputable def c2034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2034trl c2034trr
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2034t⟩
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tll.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tlr.values = true := by
  decide +kernel
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034trl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034trl.values = true := by
  decide +kernel
theorem c2034trr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034trr.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2034trl c2034trr (by decide +kernel) c2034trl_closed c2034trr_closed
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 22377441217
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc1cc3040cc10f30400c1000c03001cc00430c1
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cff30c300cfcc33e000f8c03e00cf830c3
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 23657441217
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf2333c8cf32330c8c332303c83f01003043c01000c030010cc04c032
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc33c30f30c03c30ff0c0c0303c0c0c3e33fc8003e0000c30c3
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 745489297
noncomputable def c2037tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33030ccc030f3300c030f00c0ccc0c330f0cc00330000c33030c0cc33330
noncomputable def c2037tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccc1f33040cc10c30730c1c3307300100307330cf0c30330c0c00700c1
noncomputable def c2037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2037tll c2037tlr
noncomputable def c2037trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3e300fb3ccdf33343ccd300c80ccdc3334c0cdcf304fcc1f0334cccd
noncomputable def c2037trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf3333cf30f3303cc30f3033cfc033003cfc33ec0cf8c33e300cf00f3
noncomputable def c2037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c2037trl c2037trr
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c2037t⟩
theorem c2037tll_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tll.values = true := by
  decide +kernel
theorem c2037tlr_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tlr.values = true := by
  decide +kernel
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2037tll c2037tlr (by decide +kernel) c2037tll_closed c2037tlr_closed
theorem c2037trl_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037trl.values = true := by
  decide +kernel
theorem c2037trr_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037trr.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c2037trl c2037trr (by decide +kernel) c2037trl_closed c2037trr_closed
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 745577297
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc130040c100c0c30f0330c1
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c3fb03333cc03e03f70fdc0c80fe
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 745441337
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3030703200fbc0c00c000c3030c01
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 745505357
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf03200f80c100c3c0c3004c0d
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 745585357
noncomputable def c2041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e03f80c100c3c0c3004c3d
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2041t⟩
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  decide +kernel
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 10985441397
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e33cc0c100c3c0c3007032
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 745505437
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc304cc1f304c0100c3c30f0f00c1
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cfbf3e33cc33ec0c803ec0fb33e
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 745585437
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ff803e0ffbffef3f40c133f7c3c00c3c303007032
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 10985441477
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323307cc1c0c80c100c3c3c30070c1
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333cf3ec0f833eccfbf3e
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 745489497
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3c0c8ccdf33403e3004f3cfcf3c3c00c3c300cf00c1
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 745497497
noncomputable def c2047tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x239bf2739f08e6e39ce7c239bce739f08e6e000e7c0008cf8ccd40023c67335239b80739f08e6fc9f26c239b8e7c9b08e6f39f26c08b88000c9c0000000060239480001808e6e01f26c00088f8ccd4
noncomputable def c2047tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11c8e73e5d047201cf97571c8073e5d00013e339140000f8ce4501163e33914045cf8ce455c72000f894000339a7110472000f89400000032018e6f3e4e7c004580002010001c670804002719cd2d
noncomputable def c2047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446939732464) c2047tll c2047tlr
noncomputable def c2047trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8f27c665002339f19948b8ce7c665002239f1994008807c66522e201f19948b88e7c66504733e4f97411c8f93e5d5c723e4f97411cf273e5d047339cf97571cce73e5d5c73c9cf97571ccf93e5d
noncomputable def c2047trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11ccf8cbf30000ce562ec11c8f8cbf3047339f2ecc11c807cbb3047239f2ecc11cf27cbb30116001e24c0024f8caf25c72000120c007719caea22c80000e08002000058e00083e32bc80007195893
noncomputable def c2047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599402202725) c2047trl c2047trr
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1588213530205) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1c9f273e0e7ce33801f27c98f93e4e739cc73980739f183e300018000), (unpackWindows 7 3 5 0xb8e411c91710022022c0020000), c2047t⟩
theorem c2047tll_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tll.values = true := by
  decide +kernel
theorem c2047tlr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tlr.values = true := by
  decide +kernel
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446939732464) c2047tll c2047tlr (by decide +kernel) c2047tll_closed c2047tlr_closed
theorem c2047trl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047trl.values = true := by
  decide +kernel
theorem c2047trr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047trr.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599402202725) c2047trl c2047trr (by decide +kernel) c2047trl_closed c2047trr_closed
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1588213530205) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 745505497
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334cc1f304ccd30040c100c3c30f0f30c1
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cf33e00fb03e0cf8f3e
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 745577497
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3d03f4cfd30040c100c3c30f0f03c1
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30ffbc3333cc03e3ff7ffdc0c80fe
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 745585497
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33ff803e0ffbffef3f40c133f7c3c00c3c303007032
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 745585537
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0fe0ffb03233f4ffd00f83c130040c133f00300fc3c3c0ff0c3d
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 745505557
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e33cf03ec0c803e0cfb0c13304c0100c3c3c0304ccd
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 745585557
noncomputable def c2053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c3c3c3004cfd
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2053t⟩
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  decide +kernel
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 745489577
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d3c0343cfc0c00400c13c0f0033c000c0003c0c0f030fc
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc30fe00ff830f3033c8003e0f334c032003c800fe
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 745569577
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4c0103043fc00c3c3c33f0ffc
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e3ff70320fc8cfe
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 8425441597
noncomputable def c2056tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc1033043cc10c30730010030730c13ccf0c33c0ccf0f03c000c0033000cf03001
noncomputable def c2056tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33f3ccfcc33f3cf30c33c0ccf033cc30f3cc3cc033e000f8c03e30cf83cf3
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2056t⟩
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tl.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tr.values = true := by
  decide +kernel
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 10985441597
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3333c33e00fb03eccfb0c13304c0100c3c3c0307032
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 809489377
noncomputable def c2058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf03200f80c100c0c0c3007c0d
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2058t⟩
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  decide +kernel
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 809489577
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03400c10c034033c000c0003c0c0f03001
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc00fe0c3cc0cf20f334c032003c8003e
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 809569377
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e33cf03ec0c803e0cfb0c13304c0100c0ccc0307c3d
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 809569577
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f300fb0320fc83fe33f40c1f0f43fc00c0cfc3004ffd
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 8617441337
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0c803e33ccc0100c000c30300c1
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 8617441377
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c03e33cc0c100c0c0c3007032
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 8617441397
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00f8cf3003c0c100c0c0c3007032
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c2065M : Machine 4 := unpackMachine4 15017497217
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8968003c4d0000f7e2cd400061f8b3500083c5a8940003f1620100018b514440448078b35011200008040d9e1ef7e003663c3df800d980787d8000000006012d980001800366f7bdf800000003201
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1af7e271c006e1f89c700018b45aac0003f11693225a000267c0068f169c7000987e23680050f168d20008f7e23688920000382001b87bf1340068f0fc4d000800012380448007693
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1809775693) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x61f87bf001e078b0f0fc3def7bc0018000), (unpackWindows 5 3 5 0x112d001a02240020000), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1809775693) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 15017505217
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3307cc133340c100c3c3030070c1
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcf8cf3f3cf33e00fb03e0cf8f3e
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 15017577217
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f40fd33f40c100c3c3030043c1
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff8cf3f3cc03e3ff7ffdc0c80fe
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 15017585217
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc3ffff83fe3ff8cf3c0c8cfdf3f4c0100c3c30030403e
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 21417441337
noncomputable def c2069tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff303ccc0cf300f0c000c00c3000c3030cc
noncomputable def c2069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8cc3230cc800c10f00433010fc04c032
noncomputable def c2069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c2069tll c2069tlr
noncomputable def c2069trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc30f30f3cc003e333c8c3f233fc80c3e
noncomputable def c2069trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcfcff3cffcff3f3c0fcfc3f3ccfcf0ff
noncomputable def c2069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2069trl c2069trr
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2069t⟩
theorem c2069tll_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tll.values = true := by
  decide +kernel
theorem c2069tlr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tlr.values = true := by
  decide +kernel
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c2069tll c2069tlr (by decide +kernel) c2069tll_closed c2069tlr_closed
theorem c2069trl_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069trl.values = true := by
  decide +kernel
theorem c2069trr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069trr.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2069trl c2069trr (by decide +kernel) c2069trl_closed c2069trr_closed
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 21417441377
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0fc33e00fb03eccfb0c13304c0100c0ccc0307032
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 1065441237
noncomputable def c2071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3030703200f83cc00c000c0330c01
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2071t⟩
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  decide +kernel
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 1065505257
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd0033700cdcf30730c10f3040fc1003043001cc00403cc000c003f030f3030c1
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf3033cc3cf30c3ccc33e00ffb30f3300f8c332000f8c032c33343ccd00cc8033e
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 1065545257
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3e33cf03203f70fd00f80c13007c013f300300f333ccff330c1
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 1065585257
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0f04c3d03f4c0100c03f00f300c1
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e3ff70320fc80fe
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 1065505277
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e03f80c100c03cc3004c0d
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 1065553277
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3c0fb03200f80fec304c0103043cc00c0ccccf30c3d
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 1065585277
noncomputable def c2077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e03f80c100c03cc3004c3d
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2077t⟩
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  decide +kernel
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 4905441297
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e33cc0c100c03cc3007032
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 8745441297
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c100f30c3cc000c0033030cc03001
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033c30f3cc3cc00cf300f8033ecf304c032000f8c33e
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 17705441297
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffcf303fcc3ec0c803e33cc0c13007c013f300300f333ccff330c1
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 18985441297
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cf30c010304ccc00c00ccc3303cc
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03f30fccf300f8c33f0cc03f
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 1065585337
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fe0c3cc003ecc0f4c03203cf800c10330403cc000c00f300c00433c1
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 1065505357
noncomputable def c2083tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f01cfc043001cc0040f0130f300fcc000c00ff000f30cfcc
noncomputable def c2083tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd0cf373fc1cc03430cdccf040fc10c30730c10cf043fc1
noncomputable def c2083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2083tll c2083tlr
noncomputable def c2083trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33e30cf8cff2000f8c03e00fc8c3f20ff373fcd300c80ff2
noncomputable def c2083trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc30f3cc3cc0ff330ff80ffe33cf8c0fe00ff8cffe
noncomputable def c2083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c2083trl c2083trr
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2083t⟩
theorem c2083tll_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tll.values = true := by
  decide +kernel
theorem c2083tlr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tlr.values = true := by
  decide +kernel
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2083tll c2083tlr (by decide +kernel) c2083tll_closed c2083tlr_closed
theorem c2083trl_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083trl.values = true := by
  decide +kernel
theorem c2083trr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083trr.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c2083trl c2083trr (by decide +kernel) c2083trl_closed c2083trr_closed
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 1065585357
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c130f4c0100c03f00f30301
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03ec0c80f20fc80fe
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 1065457377
noncomputable def c2085tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x35e600000100583a10074d5600043400001004a7980000040170a7801d35580435e0074d5600000000000c000000691243000001001d368d1635e0074d560
noncomputable def c2085tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3563400077934435e1d36984539c2800077934a58d0001de4d58d780000607583a10000181d000000003100400004490c40170a7800006074010d4da45e25
noncomputable def c2085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 255464654767105) c2085tll c2085tlr
noncomputable def c2085trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x10000034384344000007027981000001c0a1604000007022963474d559e4d58d1d35567935e6001d339a4e70a1d3556790043474d559e5e60e1d355c85
noncomputable def c2085trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3a16000074c4c010d0001d31329e6000074c4cd7980001d31310d5801d3355963560074cd560000074da4449e60e0001e14e70a5801d3355800004da44903
noncomputable def c2085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18942676238) c2085trl c2085trr
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426181022501461) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1d36801d34da45a4490001c0000), (unpackWindows 18 3 6 0x60e85635e10d79c29e60e70e85835e60a79858d58435670a59e60e35634a58d00434e70a000100000), c2085t⟩
theorem c2085tll_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tll.values = true := by
  decide +kernel
theorem c2085tlr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tlr.values = true := by
  decide +kernel
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 255464654767105) c2085tll c2085tlr (by decide +kernel) c2085tll_closed c2085tlr_closed
theorem c2085trl_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085trl.values = true := by
  decide +kernel
theorem c2085trr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085trr.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18942676238) c2085trl c2085trr (by decide +kernel) c2085trl_closed c2085trr_closed
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426181022501461) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 1065489377
noncomputable def c2086tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330103f3030010f0040f0c000c003f000c3003cc
noncomputable def c2086tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c83fcd300c83ccd003040fc10c33433cd
noncomputable def c2086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c2086tll c2086tlr
noncomputable def c2086trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf8c3f233fc8c0f230cc80f3233cc8ccf2
noncomputable def c2086trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc3cf30cfcc30f300ff80ffe003cc0cf3
noncomputable def c2086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c2086trl c2086trr
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2086t⟩
theorem c2086tll_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tll.values = true := by
  decide +kernel
theorem c2086tlr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tlr.values = true := by
  decide +kernel
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c2086tll c2086tlr (by decide +kernel) c2086tll_closed c2086tlr_closed
theorem c2086trl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trl.values = true := by
  decide +kernel
theorem c2086trr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trr.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c2086trl c2086trr (by decide +kernel) c2086trl_closed c2086trr_closed
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 1065497377
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3400c103f043001000c003f000f300c01
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc03fe0c3cc0f320f334c03200cc8003e
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 1065537377
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22f678daaf6acc80f1649cb3a0002a740003d23201ab3a0002a74045c6cfda5676a00008072ce80f19540116000080400200f1b2c0000000060000059e9180ab3a03c65500000003201
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x458007893676a001e24d9961e32cf66658001fb1b7561e32cf600011b3d20c00259e958e000078d9e4bb5200003825eea03c59648b200003820008000163b7560007ec6
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490869876297) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1b00f18d9f67a40038000), (unpackWindows 12 3 5 0xcb3b56748bde599ab32ced57bab32cdd58022c0020000), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490869876297) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 1065569377
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc0cf3000f8c03203cc803fe0c3f400c103f0403cc000c003f00c0043cfd
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 1065577377
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf300ff830f303cc803fd300c8003e0c3f400c103f0403cc000c003f00c0043cfd
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 1065585377
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc0cf3000f8c03203cc803fe0c3f400c103f0403cc000c003f00c0043cfd
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 1065449397
noncomputable def c2092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc0cf0
noncomputable def c2092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30343c1cf04fc103070c1cf30c013c04cc1
noncomputable def c2092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2092tll c2092tlr
noncomputable def c2092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cfb0f2cfc803e3f3703233343cdcf37332
noncomputable def c2092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3333ccccf3cff8c3303fb0fe0ff8333
noncomputable def c2092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2092trl c2092trr
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2092t⟩
theorem c2092tll_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tll.values = true := by
  decide +kernel
theorem c2092tlr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tlr.values = true := by
  decide +kernel
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2092tll c2092tlr (by decide +kernel) c2092tll_closed c2092tlr_closed
theorem c2092trl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092trl.values = true := by
  decide +kernel
theorem c2092trr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092trr.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2092trl c2092trr (by decide +kernel) c2092trl_closed c2092trr_closed
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 1065457397
noncomputable def c2093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x301c004c01cf330cc0f300013fc03f0cfc30f000c00f033c00cc
noncomputable def c2093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c340cd0c3700d303730d3f043c1cf070c13c040c1330400d
noncomputable def c2093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c2093tll c2093tlr
noncomputable def c2093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03e0fc80f2c3cb3f20cc8032c0cb3cd33343cd3f37332
noncomputable def c2093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc0f3c3cc3f3cccf3fe0ccf0feccf80fe0ff8f33
noncomputable def c2093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2093trl c2093trr
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2093t⟩
theorem c2093tll_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tll.values = true := by
  decide +kernel
theorem c2093tlr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tlr.values = true := by
  decide +kernel
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c2093tll c2093tlr (by decide +kernel) c2093tll_closed c2093tlr_closed
theorem c2093trl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093trl.values = true := by
  decide +kernel
theorem c2093trr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093trr.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2093trl c2093trr (by decide +kernel) c2093trl_closed c2093trr_closed
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 1065465397
noncomputable def c2094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c3303cccf30cf000c00f0c3c00cc
noncomputable def c2094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3f04c0d3c343c103070c133073c1
noncomputable def c2094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c2094tll c2094tlr
noncomputable def c2094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ecfc803ec0fb332cf34fcdc0cb0f2
noncomputable def c2094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccccf3333cf3fe03fb0fe0ff8333
noncomputable def c2094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2094trl c2094trr
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2094t⟩
theorem c2094tll_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tll.values = true := by
  decide +kernel
theorem c2094tlr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlr.values = true := by
  decide +kernel
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c2094tll c2094tlr (by decide +kernel) c2094tll_closed c2094tlr_closed
theorem c2094trl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trl.values = true := by
  decide +kernel
theorem c2094trr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trr.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2094trl c2094trr (by decide +kernel) c2094trl_closed c2094trr_closed
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 1065489397
noncomputable def c2095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc300cc003300c0c300f0c3c333000c03303cc0cf0
noncomputable def c2095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0d0f073c13f040c1c304c010f333cc3c04cc1
noncomputable def c2095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2095tll c2095tlr
noncomputable def c2095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f833ec3cb3f200f8fcdc0c83cdc334ccdcf37332
noncomputable def c2095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30ccf3333ccc033c0cc3fe03fb0fecff8c33
noncomputable def c2095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2095trl c2095trr
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2095t⟩
theorem c2095tll_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tll.values = true := by
  decide +kernel
theorem c2095tlr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tlr.values = true := by
  decide +kernel
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2095tll c2095tlr (by decide +kernel) c2095tll_closed c2095tlr_closed
theorem c2095trl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trl.values = true := by
  decide +kernel
theorem c2095trr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trr.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2095trl c2095trr (by decide +kernel) c2095trl_closed c2095trr_closed
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 1065497397
noncomputable def c2096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc004c01cf330cc0f300013fc03f0cfc30f000c00f033c00cc
noncomputable def c2096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0d303400dc03430dcf04cc10f040c1cc04f01c304fc1
noncomputable def c2096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2096tll c2096tlr
noncomputable def c2096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f833ecfcb0f20fc803ecccb0320cc8fcd0f373cd00c80f2
noncomputable def c2096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf303cf0f30fcc333cccc3fe03fb0fecff8f33
noncomputable def c2096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2096trl c2096trr
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2096t⟩
theorem c2096tll_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tll.values = true := by
  decide +kernel
theorem c2096tlr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tlr.values = true := by
  decide +kernel
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2096tll c2096tlr (by decide +kernel) c2096tll_closed c2096tlr_closed
theorem c2096trl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096trl.values = true := by
  decide +kernel
theorem c2096trr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096trr.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2096trl c2096trr (by decide +kernel) c2096trl_closed c2096trr_closed
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 1065505397
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3400c100f04300d03f303001000c00cf000f303f01
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3033f80f330c3cc0c3e30fc8cff2000f800fe
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 1065569397
noncomputable def c2098tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff003330cc33c03f000c00f0c3c33f0
noncomputable def c2098tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf73c13f04c3dc304cc13004f0103043c1
noncomputable def c2098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2098tll c2098tlr
noncomputable def c2098trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3f200fb03ec0cb3320ff73fd3ff70f2
noncomputable def c2098trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccccf3333cf3fe03fb0fe0ff8333
noncomputable def c2098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2098trl c2098trr
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2098t⟩
theorem c2098tll_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tll.values = true := by
  decide +kernel
theorem c2098tlr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tlr.values = true := by
  decide +kernel
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2098tll c2098tlr (by decide +kernel) c2098tll_closed c2098tlr_closed
theorem c2098trl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098trl.values = true := by
  decide +kernel
theorem c2098trr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098trr.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2098trl c2098trr (by decide +kernel) c2098trl_closed c2098trr_closed
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 1065577397
noncomputable def c2099tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c043cccf30c0133c00cc00c00f0c3c30cc
noncomputable def c2099tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f4f3d03f73c1c304cc10f04fc1
noncomputable def c2099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2099tll c2099tlr
noncomputable def c2099trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3f200fb03ec0cb3320ff73fd3ff70f2
noncomputable def c2099trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccccf3333cf3fe03fb0fe0ff8333
noncomputable def c2099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2099trl c2099trr
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2099t⟩
theorem c2099tll_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tll.values = true := by
  decide +kernel
theorem c2099tlr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tlr.values = true := by
  decide +kernel
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2099tll c2099tlr (by decide +kernel) c2099tll_closed c2099tlr_closed
theorem c2099trl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099trl.values = true := by
  decide +kernel
theorem c2099trr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099trr.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2099trl c2099trr (by decide +kernel) c2099trl_closed c2099trr_closed
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 1065585397
noncomputable def c2100t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc30f3003f8c032000f80cfe0c0f400c100f0403cc000c00cf00c0043f3d
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2100t⟩
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  decide +kernel
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 1065505437
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c13ff3ffc3007cfc0ff3c3c00c3c3033f33fc
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3ccf8f3efcf803ec0fbccdf304ccdc0c833e
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 1065545437
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc010ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3e33cf0320304cfdf3f403e
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 1065585437
noncomputable def c2103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc010ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc03e33f7cfdc0c83fe
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2103t⟩
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tl.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 1065505457
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf8cf3c0fb03200f833e33040c1c3073fc00c03fc3004ccd
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 1065545457
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf300fbcfdc0cbc3e0304c01f004ffc00c03fcfff0cfd
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 1065585457
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c03fc3004cfd
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 1065449477
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1fff0c0103073fc00c30300ff0ffc
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf333fbcfe33cc03ef307c0dc0cb03e
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 1065505477
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfcfe33cfc3e00f8c3e33fbc0df0040c1fff00300ff0ffc3007032
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 1065553477
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1fff0c01f0043fc00c0cfcf3f0ffc
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cccfec0c803ef0fbcfe
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 1065585477
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e33f80c100c03fc3007c3d
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 2345441497
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff33fc30040fc00c3030c0f30fc
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf3303f03e330703200f8c33
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 4905441497
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333f03200fb03e30040c100c03fccff30c1
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 8745441497
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0c803e33ccc0100c033c0ff00c1
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 11305441497
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccccf0cf803ec0fb33e33040c1c3073fc00c03fc3007032
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 17705441497
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33cc03ef0fbcf30304c01f004ffc00c03fcfff3032
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 18985441497
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fccf300fbc33f3cc0c1fff0c010ff003033f3cfc3ff3032
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 21545441497
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc03e33cc0c100c03fc3007032
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 1065585537
noncomputable def c2118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8cf300f8ffdc0c80fe30f40c10f043fc00c03f03004cfd
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2118t⟩
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  decide +kernel
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 1065505557
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034cc10f073c130040c100c03fccff30c1
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe33cc0fec3f83fec0f833e3f3703200fb33e
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 1065545557
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff43ffd3c3f40fc10c3f7f0fdfc007f3fc0c00433fc000c003fc3cff000c1
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cff3fe0cff8f3fe0c3ccf03efc0fbc032ffff4c032000f803fe
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 1065585557
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe33cc03e3ff703203f83c130f4c0100c03fc0304cfd
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 1065457577
noncomputable def c2122tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5eac0000806ccd00f19d8011600008048bd00f19d80000000060000065e9180000803c72b28bd00f19d8
noncomputable def c2122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6516001f5148bd1e39b3d5d16001f516ccd0000b1d0000000c8040003d23201a2f40002c74045c72fd25
noncomputable def c2122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1763889381889) c2122tll c2122tlr
noncomputable def c2122trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x800016388b20000382d5880000e099459e33a695eac03c59940459e33a695d1678ce9a75661e33a69
noncomputable def c2122trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x66ac001e24c04580078935eac001e24ecca00f15ce000078e5e488ba00f15cea2e803c5738000472f483
noncomputable def c2122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 643732878) c2122trl c2122trr
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3669512715589) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1c80f18e5f97a40038000), (unpackWindows 14 3 5 0x2ccd517a22f4cd597ab5994a2e845d3566328b5d16022c0020000), c2122t⟩
theorem c2122tll_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tll.values = true := by
  decide +kernel
theorem c2122tlr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlr.values = true := by
  decide +kernel
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1763889381889) c2122tll c2122tlr (by decide +kernel) c2122tll_closed c2122tlr_closed
theorem c2122trl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trl.values = true := by
  decide +kernel
theorem c2122trr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trr.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 643732878) c2122trl c2122trr (by decide +kernel) c2122trl_closed c2122trr_closed
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3669512715589) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 1065489577
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33400c103f0430cd03cf003fc000c00ff000cf03001
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0ffe0c3cc03f303fc8003e0ff34c032033c803fe
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 1065497577
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3343ccd03f04030d03c343001030040ff0000c003f000ff000c1
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf303fcc03fe03ff830f303cc80ff20ff34c03200cc8003e
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 1065529577
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd0f04c010304c3d3ff3cfc0ff03f000c3c30f0f3ffc
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f3fff83fe3ff8cf333f803e03fb0323ff7ffd0fcbcfe
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 1065537577
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd03043c130f7ffc30043fc00c03f03ff3c01
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f33ffbffe33cc03e03fb0323ff7ffd0fc83fe
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 1065569577
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c10f043fc00c03f003f0c01
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e3ff70320fc80fe
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 1065577577
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0f04c3d03f4c0100c03f00ff00c1
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e3ff70320fc80fe
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 1065585577
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe33cc03ec0c83f203f8cfd0f04c3d30040300fc03fc0304ffd
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 1065449597
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf04cc10f040c1cff0c01c3070fcc0f00fccfc0030c0c03f03fc03fc
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3fec3f83fe33cf03ec0c803ecf34c0d33343cd3f340fe
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 1065457597
noncomputable def c2131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01cff0001c004ff000c03f0cfc03fc
noncomputable def c2131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700d3034fc1c3043c1cf0400d
noncomputable def c2131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2131tll c2131tlr
noncomputable def c2131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fb03200f8fcd33343cdcf34032
noncomputable def c2131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0f30ffb3fe03cccf3
noncomputable def c2131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2131trl c2131trr
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2131t⟩
theorem c2131tll_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tll.values = true := by
  decide +kernel
theorem c2131tlr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tlr.values = true := by
  decide +kernel
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2131tll c2131tlr (by decide +kernel) c2131tll_closed c2131tlr_closed
theorem c2131trl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131trl.values = true := by
  decide +kernel
theorem c2131trr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131trr.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2131trl c2131trr (by decide +kernel) c2131trl_closed c2131trr_closed
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 1065465597
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3034ccdcf070c10f04fc130043fccff33f000c03f03fc00c1
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf30ffb3fe0fcf03e03fb032cf34fcd00fb0fe
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 1065489597
noncomputable def c2133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf0ff000f303c3cc03f000c0330ccc33f0
noncomputable def c2133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c343c1cf04fc103070c1cff0c013c04cc1
noncomputable def c2133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2133tll c2133tlr
noncomputable def c2133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2cf34fcdc334ccd0f37032
noncomputable def c2133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3feccf80fec3f80f3
noncomputable def c2133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2133trl c2133trr
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2133t⟩
theorem c2133tll_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tll.values = true := by
  decide +kernel
theorem c2133tlr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tlr.values = true := by
  decide +kernel
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2133tll c2133tlr (by decide +kernel) c2133tll_closed c2133tlr_closed
theorem c2133trl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trl.values = true := by
  decide +kernel
theorem c2133trr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trr.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2133trl c2133trr (by decide +kernel) c2133trl_closed c2133trr_closed
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 1065497597
noncomputable def c2134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c004c010c043fccff33f000c03f03fc0001
noncomputable def c2134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd303430dcc34fc100343c1c304cc1cf0700d
noncomputable def c2134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2134tll c2134tlr
noncomputable def c2134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec3c83f2cfc8332ccc8032cf34fcdc0c80f2
noncomputable def c2134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3feccf80fec3f80f3
noncomputable def c2134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2134trl c2134trr
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2134t⟩
theorem c2134tll_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tll.values = true := by
  decide +kernel
theorem c2134tlr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tlr.values = true := by
  decide +kernel
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2134tll c2134tlr (by decide +kernel) c2134tll_closed c2134tlr_closed
theorem c2134trl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134trl.values = true := by
  decide +kernel
theorem c2134trr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134trr.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2134trl c2134trr (by decide +kernel) c2134trl_closed c2134trr_closed
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 1065505597
noncomputable def c2135tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3043001cc00400c130ff00ffc000c00ff000ff0cffc
noncomputable def c2135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cdcc03430cdcc3343fc10cf0733c103f073fc1
noncomputable def c2135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c2135tll c2135tlr
noncomputable def c2135trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3e00cf8c33e03cf8003e0ff373fcd300c8c03e
noncomputable def c2135trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3cc3cc0ff30ffcccffe00ff8c3fe03ff830f3
noncomputable def c2135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2135trl c2135trr
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2135t⟩
theorem c2135tll_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tll.values = true := by
  decide +kernel
theorem c2135tlr_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tlr.values = true := by
  decide +kernel
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c2135tll c2135tlr (by decide +kernel) c2135tll_closed c2135tlr_closed
theorem c2135trl_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135trl.values = true := by
  decide +kernel
theorem c2135trr_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135trr.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2135trl c2135trr (by decide +kernel) c2135trl_closed c2135trr_closed
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 1065569597
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe33cc03e3ff703203f8c3d03043c10ff00300fc00fc3004cfd
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 1065577597
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c03f00ff00c1
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e0ff4ffdc0c80fe
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 1065585597
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff8cf300f8ffdc0c80fe30f40c10f043fc00c03f03004cfd
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 1129449377
noncomputable def c2139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3001c03300cccc3330ccf0000c0c030303c000cc
noncomputable def c2139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03733c10c03403c10030430c1cc30433c1
noncomputable def c2139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c2139tll c2139tlr
noncomputable def c2139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f8c332000f8c032ccc3403cd30f340332
noncomputable def c2139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cc0cf30f3cc30f3303f80cfe333fb30f3
noncomputable def c2139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2139trl c2139trr
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2139t⟩
theorem c2139tll_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tll.values = true := by
  decide +kernel
theorem c2139tlr_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tlr.values = true := by
  decide +kernel
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c2139tll c2139tlr (by decide +kernel) c2139tll_closed c2139tlr_closed
theorem c2139trl_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139trl.values = true := by
  decide +kernel
theorem c2139trr_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139trr.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2139trl c2139trr (by decide +kernel) c2139trl_closed c2139trr_closed
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 1129449477
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3e33cf0323f37fcd00f83cd03070c1300403003f30fcf0073cd
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 1129489397
noncomputable def c2141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c03030ccc30f3000c0330ccc000c
noncomputable def c2141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334f0d0334fc103070c13304c0d
noncomputable def c2141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c2141tll c2141tlr
noncomputable def c2141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec3cb3f200fb0320f373cd3f37332
noncomputable def c2141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3333cc033ccfb0fecffb033
noncomputable def c2141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2141trl c2141trr
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2141t⟩
theorem c2141tll_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tll.values = true := by
  decide +kernel
theorem c2141tlr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tlr.values = true := by
  decide +kernel
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c2141tll c2141tlr (by decide +kernel) c2141tll_closed c2141tlr_closed
theorem c2141trl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141trl.values = true := by
  decide +kernel
theorem c2141trr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141trr.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2141trl c2141trr (by decide +kernel) c2141trl_closed c2141trr_closed
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 1129489597
noncomputable def c2142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0433cccf0c013cc003c00c0330ccc303c
noncomputable def c2142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3034f0d03373c1c304cc10f04fc1
noncomputable def c2142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2142tll c2142tlr
noncomputable def c2142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec3cb3f200fb0320f373cd3f37332
noncomputable def c2142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cf0f333cc3feccf80fec3fb3fe
noncomputable def c2142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2142trl c2142trr
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2142t⟩
theorem c2142tll_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tll.values = true := by
  decide +kernel
theorem c2142tlr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tlr.values = true := by
  decide +kernel
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2142tll c2142tlr (by decide +kernel) c2142tll_closed c2142tlr_closed
theorem c2142trl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142trl.values = true := by
  decide +kernel
theorem c2142trr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142trr.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2142trl c2142trr (by decide +kernel) c2142trl_closed c2142trr_closed
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 1129505217
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c83f0d00f340fcd0030403c1000c030010fc04300d
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3033f830f3033cc0c3e30fc8cff2000f800fe
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 8809513217
noncomputable def c2144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc103070c13304c0100c303030c0f01
noncomputable def c2144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb3cd3f34ccd3c340cdc3343cd
noncomputable def c2144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2144tll c2144tlr
noncomputable def c2144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffb33ec3fb03ec3cb3f200f833e
noncomputable def c2144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cff3ccccf3333cc00f
noncomputable def c2144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2144trl c2144trr
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2144t⟩
theorem c2144tll_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tll.values = true := by
  decide +kernel
theorem c2144tlr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tlr.values = true := by
  decide +kernel
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2144tll c2144tlr (by decide +kernel) c2144tll_closed c2144tlr_closed
theorem c2144trl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144trl.values = true := by
  decide +kernel
theorem c2144trr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144trr.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2144trl c2144trr (by decide +kernel) c2144trl_closed c2144trr_closed
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 21609513217
noncomputable def c2145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc133c0c0100c00f0c3c0f01
noncomputable def c2145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf340cd3f04c0d3c370cd
noncomputable def c2145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2145tll c2145tlr
noncomputable def c2145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb33e03fb0fe00fb03ecccb0f2cfc833e
noncomputable def c2145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfccf30ccf3333cccff3
noncomputable def c2145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2145trl c2145trr
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2145t⟩
theorem c2145tll_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tll.values = true := by
  decide +kernel
theorem c2145tlr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tlr.values = true := by
  decide +kernel
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2145tll c2145tlr (by decide +kernel) c2145tll_closed c2145tlr_closed
theorem c2145trl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145trl.values = true := by
  decide +kernel
theorem c2145trr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145trr.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2145trl c2145trr (by decide +kernel) c2145trl_closed c2145trr_closed
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 1129529477
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf300fbffdc0cbc3e0ff7c010307cfc00c0cfc3004ffd
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 1129569377
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf430fd0c0f403c103f04333d0c00403cc03f3000cc000c00ff00333000c1
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3033cc03fe003f80cfe03ff8033203cc83ffd00ff433fd300c8003e
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 1129569397
noncomputable def c2148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c043cccf30c013fc00cc00c03f0cfc30cc
noncomputable def c2148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f4f3d03f73c1c304cc10f04fc1
noncomputable def c2148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2148tll c2148tlr
noncomputable def c2148trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3f200fb03ec0cb3320ff73fd3ff70f2
noncomputable def c2148trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccccf3333cf3fe03fb0fe0ff8333
noncomputable def c2148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2148trl c2148trr
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2148t⟩
theorem c2148tll_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tll.values = true := by
  decide +kernel
theorem c2148tlr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tlr.values = true := by
  decide +kernel
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2148tll c2148tlr (by decide +kernel) c2148tll_closed c2148tlr_closed
theorem c2148trl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148trl.values = true := by
  decide +kernel
theorem c2148trr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148trr.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2148trl c2148trr (by decide +kernel) c2148trl_closed c2148trr_closed
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 1129569577
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c130f43fc00c03f003f0c01
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e3ff70320fc80fe
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 1129569597
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c10f043fc00c03f003f0c01
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cc03e0ff4ffdc0c80fe
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 1129585217
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff8cf300fb0320fc80fe0ff4c3d33f40c100c0c010f04ffd
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 8809593217
noncomputable def c2152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc13cc0c0100c0330ccc0f01
noncomputable def c2152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f43fdcff40fd3f04c3d3cf70fd
noncomputable def c2152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2152tll c2152tlr
noncomputable def c2152trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe0cfb33e03f803ecccb0f2cfcb03e
noncomputable def c2152trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3f3cff8cf30fccff3
noncomputable def c2152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2152trl c2152trr
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2152t⟩
theorem c2152tll_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tll.values = true := by
  decide +kernel
theorem c2152tlr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tlr.values = true := by
  decide +kernel
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2152tll c2152tlr (by decide +kernel) c2152tll_closed c2152tlr_closed
theorem c2152trl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152trl.values = true := by
  decide +kernel
theorem c2152trr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152trr.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2152trl c2152trr (by decide +kernel) c2152trl_closed c2152trr_closed
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 21609593217
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4c3d33f40c100c03f030043c1
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc3fec0c803e03f8cf3
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 1193449237
noncomputable def c2154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe33cf03200f83fe03070c100c300c3004ccd
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2154t⟩
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  decide +kernel
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 1193449257
noncomputable def c2155tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x112000080493a356f82ca428f5be0b093a3d6f82ca42803b60b093a00ed82c0000000060290a000081c24e8000207290a356f82c
noncomputable def c2155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d20b7ae8f67481daba3d012676ae8f61482deba3d9d20001e8d40498007a359d20000080400000032018520001e8d61481daba3d
noncomputable def c2155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2287070085633) c2155tll c2155tlr
noncomputable def c2155trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24e8f5bd70a90a356f5c224e8d5bd70a90a3d6f5c2000803b669a90a00ed5c222480000e0a90200003820008000123893a00ed5c2
noncomputable def c2155trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x126b7adf4c0499dab7d38520b7adf4e7482deb7d39d20001da4e1481dab7d30008f5be73804480076938520001da4e7481dab7d3
noncomputable def c2155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 592902606) c2155trl c2155trr
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19778157117) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf5bdab780ed5bd676ac0038000), (unpackWindows 8 3 5 0x24e94850049ce90852002240020000), c2155t⟩
theorem c2155tll_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tll.values = true := by
  decide +kernel
theorem c2155tlr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tlr.values = true := by
  decide +kernel
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2287070085633) c2155tll c2155tlr (by decide +kernel) c2155tll_closed c2155tlr_closed
theorem c2155trl_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155trl.values = true := by
  decide +kernel
theorem c2155trr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155trr.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 592902606) c2155trl c2155trr (by decide +kernel) c2155trl_closed c2155trr_closed
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19778157117) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 1193449337
noncomputable def c2156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8cf3333703200f8c01030400c00c0c30c0300cd
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2156t⟩
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  decide +kernel
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 1193449357
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c300c3004ccd
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 1193449397
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc304cc13034c0100c3030c0300c1
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3fe30cf0fe00fb03e03f83fe
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 1193449437
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffb3fec0cb0cd333403ec304c01030403c00c0c30c0f00cd
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 1193449457
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe33cf03200f83fe03070c100c303c3004ccd
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 1193449497
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc304cc13034c0100c3030c0f00c1
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3fe30cf0fe00fb03e03f83fe
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 1193449537
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cff30fc0ff0c01c0f33f03fc0cf000c30300fc00fc
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffb3fe03f803ec0fb0fe3f343cdcf34c0dcf04fc13337032
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 1193449557
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe33cf03ec0c803e0ffb0c13304c0100c303c0304ccd
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 1193449597
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c303c3004ccd
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 1193457217
noncomputable def c2165tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x126001e8b493a000081d8520001e8b67480007a2d9d20000080400000032010000000060004480002018520000080690a000081d
noncomputable def c2165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d20d7b68f67481d6da3d012675b68f614835eda3da428f6be0d493a3daf83524e803ae0d690a2daf83524e8b6be0d61481d6da3d
noncomputable def c2165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820183865397) c2165tll c2165tlr
noncomputable def c2165trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24e8f6bdb0a90a2daf6c224e8b6bdb0a90a3daf6c2000803ae69a90a00eb6c222480000e0a90200003820008000123893a00eb6c2
noncomputable def c2165trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x126d7b5f4c0499d6d7d38520d7b5f4e74835ed7d39d20001d64e1481d6d7d30008f6be73804480075938520001d64e7481d6d7d3
noncomputable def c2165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 584776142) c2165trl c2165trr
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19786553917) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf6bd6d7b5ed3ada03ac0038000), (unpackWindows 8 3 5 0x24e94850049ce90852002240020000), c2165t⟩
theorem c2165tll_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tll.values = true := by
  decide +kernel
theorem c2165tlr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tlr.values = true := by
  decide +kernel
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820183865397) c2165tll c2165tlr (by decide +kernel) c2165tll_closed c2165tlr_closed
theorem c2165trl_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165trl.values = true := by
  decide +kernel
theorem c2165trr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165trr.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 584776142) c2165trl c2165trr (by decide +kernel) c2165trl_closed c2165trr_closed
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19786553917) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 1193465217
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe33cc03ec0f83fec304ccd00c0c010307032
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 2473473217
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3c03c03e0ffb3fec304ccd00c0c010307032
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 8873473217
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f00f83fe33cc0cd3334c0100c0c300307032
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 15273473217
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33cc03f0ffb03200fb3fec3370c10334c0100c0c300304ccd
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 21673473217
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f343c13034ccd3fc0c0100c0cf00fc00c1
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0ffb03333c803e03f8cf3
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 1193489237
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8cf300f8ccdc0c80fe0f04c01030400c00c00f00c30c0d
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 1193489257
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c030c3004ccd
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 1193489277
noncomputable def c2173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30fcc03e03c83f20ff8ccd3f34c0100c030c0307032
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2173t⟩
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  decide +kernel
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 1193489297
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30fcc3fe0fc803e03ccccd3f34c0100c030c0307032
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 1193489337
noncomputable def c2175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc030f30003033000c303030c3330
noncomputable def c2175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cc13f040c1cc30c013c070c1
noncomputable def c2175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2175tll c2175tlr
noncomputable def c2175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb332c3c8fcd03370cd3337032
noncomputable def c2175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3fe33cf0fec0f833eccf83fe
noncomputable def c2175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2175trl c2175trr
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2175t⟩
theorem c2175tll_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tll.values = true := by
  decide +kernel
theorem c2175tlr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tlr.values = true := by
  decide +kernel
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2175tll c2175tlr (by decide +kernel) c2175tll_closed c2175tlr_closed
theorem c2175trl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175trl.values = true := by
  decide +kernel
theorem c2175trr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175trr.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2175trl c2175trr (by decide +kernel) c2175trl_closed c2175trr_closed
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 1193489357
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc30f3033cc003e00fc80ff200ff8c0320c3343ccd03004003000c303001003040332
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 1193489377
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc80c32330c83fcd0f33433cd300c800c10cc043f010c004003000c300f0c0f00430cd
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc30f303ff800f30f3cc0c3e33fc8003e30fc8c0f2333c803f203fc803fe
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 1193489397
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc8cc3230cc83fcd0f33433cd300c800c10cc043f010c004003000c300f0c0f00430cd
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc3cf3030cc30f300fcc03fe000f80c3e03fc8c0f2333c8c3f233fc80ffe
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c2179M : Machine 4 := unpackMachine4 1193489437
noncomputable def c2179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c33c0ff000f333000c0c300cc0f30
noncomputable def c2179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3304fc130340c1ccf0c013c070c1
noncomputable def c2179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2179tll c2179tlr
noncomputable def c2179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c2179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3fe33cf0fec0f833eccf83fe
noncomputable def c2179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2179trl c2179trr
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2179t⟩
theorem c2179tll_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tll.values = true := by
  decide +kernel
theorem c2179tlr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tlr.values = true := by
  decide +kernel
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2179tll c2179tlr (by decide +kernel) c2179tll_closed c2179tlr_closed
theorem c2179trl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179trl.values = true := by
  decide +kernel
theorem c2179trr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179trr.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2179trl c2179trr (by decide +kernel) c2179trl_closed c2179trr_closed
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 1193489457
noncomputable def c2180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8cf3c0fb03200f83fe33040c1c30733c00c033c3004ccd
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2180t⟩
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  decide +kernel
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 1193489497
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c033c3004ccd
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 1193489537
noncomputable def c2182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0cf000f303c3cc00f000c0330ccc30f0
noncomputable def c2182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0f073c13f070c13004f010304cc1
noncomputable def c2182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c2182tll c2182tlr
noncomputable def c2182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb032cccb0f20f373cd03370cd3334fcd
noncomputable def c2182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ffb3fe33cc0fec0f833eccfb0fe
noncomputable def c2182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2182trl c2182trr
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2182t⟩
theorem c2182tll_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tll.values = true := by
  decide +kernel
theorem c2182tlr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tlr.values = true := by
  decide +kernel
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c2182tll c2182tlr (by decide +kernel) c2182tll_closed c2182tlr_closed
theorem c2182trl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182trl.values = true := by
  decide +kernel
theorem c2182trr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182trr.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2182trl c2182trr (by decide +kernel) c2182trl_closed c2182trr_closed
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 1193489557
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c34ccd3f070c13304c0d3c0733c300703c00c003c0cf00c1
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc3feccfb0fecff803ec0fb0f2c0cb332cfc833e
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 1193489577
noncomputable def c2184t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff300ff80ff2000f830f3300c830cd0f3343001000c0033c003040cf2
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2184t⟩
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  decide +kernel
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 1193489597
noncomputable def c2185t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc0ff300ff80ff2000f830f3300c830cd0f3343001000c0033c0030403f2
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2185t⟩
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  decide +kernel
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 1193497217
noncomputable def c2186t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc30f3033cc003e00fc80ff200ff8c0320c3343ccd0030400300c0040c0100c340332
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2186t⟩
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  decide +kernel
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 1193505217
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8cf3ccfb03e0cf83fec0c8cc133340c100c0c01c30403e
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 2473513217
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0ff803e03f8cf333343c13034c0100c00f00307032
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 8873513217
noncomputable def c2189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c013c040c10cc333000c303030c0f30
noncomputable def c2189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb032ccc80f2c334ccd3034f0d0334fcd
noncomputable def c2189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2189tll c2189tlr
noncomputable def c2189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0ccc0fec3f83fec0f833ecfc8ff200fb33e
noncomputable def c2189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f0c3f30fcfccff33ccccf30fcc00f
noncomputable def c2189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2189trl c2189trr
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2189t⟩
theorem c2189tll_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tll.values = true := by
  decide +kernel
theorem c2189tlr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tlr.values = true := by
  decide +kernel
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2189tll c2189tlr (by decide +kernel) c2189tll_closed c2189tlr_closed
theorem c2189trl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189trl.values = true := by
  decide +kernel
theorem c2189trr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189trr.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2189trl c2189trr (by decide +kernel) c2189trl_closed c2189trr_closed
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 15273513217
noncomputable def c2190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320c3343ccd00f343001000c030f00f3c000c1
noncomputable def c2190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc03f303fcc0f3303fc8003e00ff830f3
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2190t⟩
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tl.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tr.values = true := by
  decide +kernel
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 21673513217
noncomputable def c2191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c2191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f23f37032ccc8ccd0f34c0dcf04fc13c373cd
noncomputable def c2191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2191tll c2191tlr
noncomputable def c2191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff833303fb0fe0ffb03e0cf8ff20fcb3f200fb33e
noncomputable def c2191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f0cff33fcfccff33ccccf30fcc03f
noncomputable def c2191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2191trl c2191trr
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2191t⟩
theorem c2191tll_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tll.values = true := by
  decide +kernel
theorem c2191tlr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tlr.values = true := by
  decide +kernel
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2191tll c2191tlr (by decide +kernel) c2191tll_closed c2191tlr_closed
theorem c2191trl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trl.values = true := by
  decide +kernel
theorem c2191trr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trr.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2191trl c2191trr (by decide +kernel) c2191trl_closed c2191trr_closed
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 1193529237
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc304cc1f304c0100c3030f0300c1
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc3fec0c803ec0fb3fe
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 1193529277
noncomputable def c2193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccffe00f83fefff8cfdf3f4c0100c3c0c0307032
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2193t⟩
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  decide +kernel
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 1193529337
noncomputable def c2194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe33cccfdc0c803ef030c0100c000c30300c1
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2194t⟩
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  decide +kernel
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 1193529357
noncomputable def c2195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe33cccfdc0c803e30040c100c3c30f030c3d
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2195t⟩
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  decide +kernel
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 1193529377
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cc3fe30fbc3e3ffb03233f7cfdf004030f030c01030403e
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 1193529437
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ff803e0ffbffef3f40c133f7c3c00c3c303007032
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 1193529457
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ff803e0ffbffef3f40c133f4c0100c3c3cf007032
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 1193529497
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f4c0100c3c30f0f00c1
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccffe33fbcfe0ffbffe
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 1193529537
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf300f80fe0ff8ffd0f04c3d33f7032
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 1193529557
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c3c3c3004cfd
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 1193529577
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f4c0100c3c30f0f00c1
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfffe33cc3fe00f8cfef3f8ffe
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 1193537217
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ff803e0ffbffef3f7c3d33f7c0100c0c010307032
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 1193545217
noncomputable def c2204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ffbc3e0ffbffec0c8cfdf3f7c0100c0c01030403e
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  decide +kernel
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 2473553217
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3307cc133f40c100c303030070c1
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffff8cf3f3cf3fe00fb03e0ff8ffe
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 15273553217
noncomputable def c2206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc3ffff83fe3ff8cf3c0c8cfdf3f4c0100c3c30030403e
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  decide +kernel
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 1193569237
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe33cccfdc0c803e0f30c0100c000c03300c1
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 1193569257
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30040c10f040cc00c00f00fc03cc
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf300f80fe0ff8ffd03f4cfd0ff7032
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 1193569277
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8cf3c0c803e03f80c130f43cc00c00cc3004cfd
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 1193569337
noncomputable def c2210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff003330cc3cc03f000c0330ccc33f0
noncomputable def c2210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f073c13f070c13004f010304cc1
noncomputable def c2210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2210tll c2210tlr
noncomputable def c2210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb032cccb0f20ff73fd03f70fd33f4ffd
noncomputable def c2210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ffb3fe33cc0fec0f833eccfb0fe
noncomputable def c2210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2210trl c2210trr
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2210t⟩
theorem c2210tll_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tll.values = true := by
  decide +kernel
theorem c2210tlr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tlr.values = true := by
  decide +kernel
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2210tll c2210tlr (by decide +kernel) c2210tll_closed c2210tlr_closed
theorem c2210trl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210trl.values = true := by
  decide +kernel
theorem c2210trr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210trr.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2210trl c2210trr (by decide +kernel) c2210trl_closed c2210trr_closed
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 1193569357
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f300f80f20fc83fe3ff40c133f4c0100c03cc0c07032
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 1193569377
noncomputable def c2212t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff30c3cc0cf3000f803f203fc803fe300c830fd0f3f43001000c003cc003040f32
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2212t⟩
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  decide +kernel
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 1193569397
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff30c3cc03f300ff80ff2000f80f33300c830fd0f3f43001000c003cc003040cf2
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 1193569437
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc010ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc03e33f7cfdc0c83fe
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 1193569457
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c803e0ff80c100c03fc3004cfd
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 1193569477
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f4c01f0040c10ff0ffc00c0cfcf3f3ffc
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf333fbcfec0c803ef0f83fe
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 1193569537
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303f83fec0c8cfd3ff403e0f04c0103040fc00c03f00ff0c3d
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 1193569557
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8cf300f8ffdc0c80fe30f40c10f043fc00c00fc3004cfd
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 1193569577
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f30fc803e0ff8cfd3ff4c0100c03fc0307032
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 1193569597
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f30fc803e0ff8cfd3ff4c0100c03fc0307032
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 1193577217
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8cf300f8ffdc0c80fe33f4c3d03f40c100c0c010f043fd
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 1193585217
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc03e0ff8cfd00c0c010307032
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 8873593217
noncomputable def c2223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c2223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c2223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2223tll c2223tlr
noncomputable def c2223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0cfb33ec3f803e0fcb3f23fcb03e
noncomputable def c2223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff333cc3f3cfcc0cf
noncomputable def c2223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2223trl c2223trr
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2223t⟩
theorem c2223tll_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tll.values = true := by
  decide +kernel
theorem c2223tlr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tlr.values = true := by
  decide +kernel
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2223tll c2223tlr (by decide +kernel) c2223tll_closed c2223tlr_closed
theorem c2223trl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223trl.values = true := by
  decide +kernel
theorem c2223trr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223trr.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2223trl c2223trr (by decide +kernel) c2223trl_closed c2223trr_closed
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 21673593217
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33cc0ff03fb03200f83fe33f43c130f4c0100c03f00304ffd
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 2537441237
noncomputable def c2225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc0c803e33ccc0100c000c03300c1
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2225t⟩
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  decide +kernel
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 2537441277
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c03e33cc0c100c00cc3007032
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 2537441297
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00f8cf3003c0c100c00cc3007032
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 2537441337
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c10033300cc000c0033030cc03001
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c30f3cc3cc03cf300f8033ecf304c032000f8c33e
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 2537441477
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf330f8cf30f3f03203070c1300403003f30fcf00403e
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 2537441497
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf33cc03ec0f8c0f33040c1c3040fc00c30303007032
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 3817489217
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc1cf30430c1cc3040cc10c0073001000c0033030cc000c1
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c30f3cc3cc03cf300f8033ec0334c032000f8c33e
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 5097449217
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf03f803ec0f8cf330370c13304c0100c30300307032
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 8937457217
noncomputable def c2233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304f010c073010304001c00733000c03303cc0c01
noncomputable def c2233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd3c340cdc334c0d0c3400dcf04fc1c03730d
noncomputable def c2233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2233tll c2233tlr
noncomputable def c2233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f833e0fcb3f200fb33203cb0323f340320ccb0f2
noncomputable def c2233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0fcf3f33fcc0f3c3cc3fe03fb0fecff8cf3
noncomputable def c2233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2233trl c2233trr
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2233t⟩
theorem c2233tll_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tll.values = true := by
  decide +kernel
theorem c2233tlr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tlr.values = true := by
  decide +kernel
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2233tll c2233tlr (by decide +kernel) c2233tll_closed c2233tlr_closed
theorem c2233trl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233trl.values = true := by
  decide +kernel
theorem c2233trr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233trr.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2233trl c2233trr (by decide +kernel) c2233trl_closed c2233trr_closed
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 8937465217
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd3034cc13f04f0d0304c013c0733000c03303cc30c1
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf33cf0fecff8ff30cf803ec0fb0f2c0cb332cfcb33e
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 8937473217
noncomputable def c2235tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c013c040c10cc333000c303030c0f30
noncomputable def c2235tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323334fcdc0c80cd3f04c0d3c370cd
noncomputable def c2235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2235tll c2235tlr
noncomputable def c2235trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3fec0cf3330cfb33ecfc803ec0fb0fe
noncomputable def c2235trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc3f0cf0f3f00fcfccff3003c30f
noncomputable def c2235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2235trl c2235trr
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2235t⟩
theorem c2235tll_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tll.values = true := by
  decide +kernel
theorem c2235tlr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tlr.values = true := by
  decide +kernel
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2235tll c2235tlr (by decide +kernel) c2235tll_closed c2235tlr_closed
theorem c2235trl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235trl.values = true := by
  decide +kernel
theorem c2235trr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235trr.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2235trl c2235trr (by decide +kernel) c2235trl_closed c2235trr_closed
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 8937497217
noncomputable def c2236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010304c010c073013cc000100c0330ccc3001
noncomputable def c2236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333730d3c340cdc034c0d3304fc1003430d
noncomputable def c2236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2236tll c2236tlr
noncomputable def c2236trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cf83f2cfc803eccc80f200cb0320ccb0f2
noncomputable def c2236trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3f33fcc3cfc3cccf3c3fb3fe03cc3f3
noncomputable def c2236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2236trl c2236trr
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2236t⟩
theorem c2236tll_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tll.values = true := by
  decide +kernel
theorem c2236tlr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tlr.values = true := by
  decide +kernel
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2236tll c2236tlr (by decide +kernel) c2236tll_closed c2236tlr_closed
theorem c2236trl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236trl.values = true := by
  decide +kernel
theorem c2236trr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236trr.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2236trl c2236trr (by decide +kernel) c2236trl_closed c2236trr_closed
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 8937505217
noncomputable def c2237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c2237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323f370320ccb0cd3034f0d0334ccd
noncomputable def c2237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2237tll c2237tlr
noncomputable def c2237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ccfb0fecffb03ec3cb3f200f833e
noncomputable def c2237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff333cc3f3cfcc0cf
noncomputable def c2237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2237trl c2237trr
noncomputable def c2237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2237tl c2237tr
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2237t⟩
theorem c2237tll_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tll.values = true := by
  decide +kernel
theorem c2237tlr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tlr.values = true := by
  decide +kernel
theorem c2237tl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2237tll c2237tlr (by decide +kernel) c2237tll_closed c2237tlr_closed
theorem c2237trl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237trl.values = true := by
  decide +kernel
theorem c2237trr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237trr.values = true := by
  decide +kernel
theorem c2237tr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2237trl c2237trr (by decide +kernel) c2237trl_closed c2237trr_closed
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2237tl c2237tr (by decide +kernel) c2237tl_closed c2237tr_closed
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 8937513217
noncomputable def c2238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c013c040c10cc333000c303030c0f30
noncomputable def c2238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb032cccb0f2c334ccd3034f0d0334fcd
noncomputable def c2238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2238tll c2238tlr
noncomputable def c2238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cf3333ccc0f3c3fb3fec0f833eccf8333
noncomputable def c2238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30fcfccff3003f30f
noncomputable def c2238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2238trl c2238trr
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2238t⟩
theorem c2238tll_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tll.values = true := by
  decide +kernel
theorem c2238tlr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tlr.values = true := by
  decide +kernel
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2238tll c2238tlr (by decide +kernel) c2238tll_closed c2238tlr_closed
theorem c2238trl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238trl.values = true := by
  decide +kernel
theorem c2238trr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238trr.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2238trl c2238trr (by decide +kernel) c2238trl_closed c2238trr_closed
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 8937577217
noncomputable def c2239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c2239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4f3dcf04fc130f40fd
noncomputable def c2239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2239tll c2239tlr
noncomputable def c2239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf803ec0fb0f23ff7032cccb3f2
noncomputable def c2239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3f3fe03fb0fe0ff8cf3
noncomputable def c2239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2239trl c2239trr
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2239t⟩
theorem c2239tll_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tll.values = true := by
  decide +kernel
theorem c2239tlr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tlr.values = true := by
  decide +kernel
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2239tll c2239tlr (by decide +kernel) c2239tll_closed c2239tlr_closed
theorem c2239trl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239trl.values = true := by
  decide +kernel
theorem c2239trr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239trr.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2239trl c2239trr (by decide +kernel) c2239trl_closed c2239trr_closed
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 8937585217
noncomputable def c2240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c2240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c2240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2240tll c2240tlr
noncomputable def c2240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f833eccf803e0fcb3f23fcb03e
noncomputable def c2240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3c3f30ffb3fe33cf3f3
noncomputable def c2240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2240trl c2240trr
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2240t⟩
theorem c2240tll_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tll.values = true := by
  decide +kernel
theorem c2240tlr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tlr.values = true := by
  decide +kernel
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2240tll c2240tlr (by decide +kernel) c2240tll_closed c2240tlr_closed
theorem c2240trl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240trl.values = true := by
  decide +kernel
theorem c2240trr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240trr.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2240trl c2240trr (by decide +kernel) c2240trl_closed c2240trr_closed
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 8937593217
noncomputable def c2241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f010304f3000c0330ccc0c01
noncomputable def c2241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfd3ff40fd3f04c3d3cf70fd
noncomputable def c2241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2241tll c2241tlr
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3cff30fcf3f3033f3feccfb0fec0fb0f2cfc803e0cf8cf3
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2241t⟩
theorem c2241tll_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tll.values = true := by
  decide +kernel
theorem c2241tlr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tlr.values = true := by
  decide +kernel
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2241tll c2241tlr (by decide +kernel) c2241tll_closed c2241tlr_closed
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 10217441217
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3c3f200f8cf3030703200c0c010c040f2
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 11497441217
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff300f3c30f3033cc03f3300c80f32000c0300100304003e
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 2) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 15337441237
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03200f8cf330040c100c300c33330c1
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 15337441277
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc03ec0f8cf303070c100c0ccc3007032
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 15337441337
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304c0320cc0430010f0043f010cf3030cc0f330030c000c00c3003c303fcc
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff0cfcc30f30f3cc3ff3000f8c3f233fc8c0f230cc8cf32333c80c3e
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 15337441377
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffccfb03e0cf8cf3c0cb0c13304c0100c0ccc030403e
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 15337441477
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cfc3e33cc3ffc0cbc010307cfc00c0cfc300403e
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 17897449217
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323307cc1f0340c100c303030070c1
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3c0f8cfef3fbcf3
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 21737457217
noncomputable def c2250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c010304ff000c03f0cfc0001
noncomputable def c2250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc33700dcf04fc10034c0d
noncomputable def c2250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2250tll c2250tlr
noncomputable def c2250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fec3fb032cf34fcd00c803e
noncomputable def c2250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcff30ffc3f303cf0f333cf3f3
noncomputable def c2250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2250trl c2250trr
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2250t⟩
theorem c2250tll_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tll.values = true := by
  decide +kernel
theorem c2250tlr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tlr.values = true := by
  decide +kernel
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2250tll c2250tlr (by decide +kernel) c2250tll_closed c2250tlr_closed
theorem c2250trl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250trl.values = true := by
  decide +kernel
theorem c2250trr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250trr.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2250trl c2250trr (by decide +kernel) c2250trl_closed c2250trr_closed
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 21737465217
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034ccd0f073c13f04c0103073f000c03f03fc30c1
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff0ffb3fe33cf03e03fb032cf34fcd00fb0fe
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 21737473217
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f343c13034ccd3fc0c0100c0cf00fc00c1
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cccf300f80fe0ffb03f
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 21737497217
noncomputable def c2253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10c073013c04001c0073f000c03f03fc0c01
noncomputable def c2253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdcc34f0d333700d3034fc10f073c1003430d
noncomputable def c2253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2253tll c2253tlr
noncomputable def c2253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33ecfc803ec0f80f2c3c833200cb032ccc83f2
noncomputable def c2253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3f3cfccff303cf0f3c3f83fecff8cf3
noncomputable def c2253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2253trl c2253trr
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2253t⟩
theorem c2253tll_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tll.values = true := by
  decide +kernel
theorem c2253tlr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tlr.values = true := by
  decide +kernel
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2253tll c2253tlr (by decide +kernel) c2253tll_closed c2253tlr_closed
theorem c2253trl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253trl.values = true := by
  decide +kernel
theorem c2253trr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253trr.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2253trl c2253trr (by decide +kernel) c2253trl_closed c2253trr_closed
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 21737505217
noncomputable def c2254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc13fc0c0100c03f0cfc0f01
noncomputable def c2254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8fcdc0c833233343cd3f04c0d3c373cd
noncomputable def c2254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2254tll c2254tlr
noncomputable def c2254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff80fec3f83fec0f833ec3cb3f200fb33e
noncomputable def c2254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3f3c3cccf30fccff3
noncomputable def c2254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2254trl c2254trr
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2254t⟩
theorem c2254tll_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tll.values = true := by
  decide +kernel
theorem c2254tlr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tlr.values = true := by
  decide +kernel
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2254tll c2254tlr (by decide +kernel) c2254tll_closed c2254tlr_closed
theorem c2254trl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254trl.values = true := by
  decide +kernel
theorem c2254trr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254trr.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2254trl c2254trr (by decide +kernel) c2254trl_closed c2254trr_closed
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 21737513217
noncomputable def c2255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c2255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cb3f23f37032ccc8ccd0f34c0dcf04fc13c373cd
noncomputable def c2255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2255tll c2255tlr
noncomputable def c2255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f30ccf3333ccf0fe0ffb33ec0f833e03fb3fe
noncomputable def c2255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f0fcf3f33fcc33f
noncomputable def c2255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2255trl c2255trr
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2255t⟩
theorem c2255tll_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tll.values = true := by
  decide +kernel
theorem c2255tlr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tlr.values = true := by
  decide +kernel
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2255tll c2255tlr (by decide +kernel) c2255tll_closed c2255tlr_closed
theorem c2255trl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255trl.values = true := by
  decide +kernel
theorem c2255trr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255trr.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2255trl c2255trr (by decide +kernel) c2255trl_closed c2255trr_closed
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 21737577217
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3fe33cc03e3ff703203f8cfd30f40fd03040300fc0c010f043fd
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 21737585217
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3ff03fb03200f83fe33f43c130f4c0100c03f00304ffd
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 21737593217
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33cc0ff03fb03200f83fe33f43c130f4c0100c03f00304ffd
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 24297441217
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00f8cf30fcf03200c0c0103043f2
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
