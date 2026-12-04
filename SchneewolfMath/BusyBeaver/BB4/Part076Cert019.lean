import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c1977M : Machine 4 := unpackMachine4 2622631447
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f31f3c4f3c00c7c313300fc00000c003c00c3c
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f233f8ffe0f34032003430d0334332
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 2622655447
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0f233fbc310000c3c00c40fd
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 2622663447
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f40f233fbc310000c3c00c4c3d
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 2622671447
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd30cbc3d00f4c3d03f4031c0c4c3c0003c00f0f3c31
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cc3e33f8cf203cb0f2f3cbcfe
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 2622679447
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0c40fdc3f40310000c3cf0f3031
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcfe33cbcf233f8c0f
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 2622695447
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff83fdffc40fd03cbf31f0c43313cf00000f00c3c00c7cf1
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 2622703447
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0c43f1f0f4ffc0000c3c33f0031
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f233fbffdf3f43fd3ff40f2
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 2622711447
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0f3c0fd03c83f200c7c310000c3c33f3c3d
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 4286567447
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe0f0ccfe03c80fe0ffbcf1f0c7f313cf00000c00c3c00c7ff1
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 4350567447
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe0f0ccfe03c80fe0ffbcf10cc7f3100c400030f0f3cf0c7ff1
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 4478567447
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c40310000c3c3cf3c31
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3030f0cffe03f8cfe0ff8003
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 4926567447
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c310cc4f3c00003c030f0031
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe0fcccfeffc40f203f83fe
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 5246567447
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cff0c40f20000c3c00c4cfe
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 5310567447
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cff0c40f20000c3c00c4cfe
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 5566567447
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cff0c40f20000c3c00c4cfe
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 5630567447
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cff0c40f20000c3c00c4cfe
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 6206567447
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c310cc7f3130f0f3c00000c00f00031
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0ccc0f333f8ffe00cc3f3
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 6334567447
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cff0c40f20000c3c00c4cfe
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 7742567447
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f3c0f2f3c7ff133f8031f0c4c3c00003003cf3f31
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 9022567447
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f3c0f2f3c7ff133fbc310cc4f3c0000c3c00c7f31
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 10302575447
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3130f0f3c00c43c000000c03300fc0
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03c8cfe3ff830dfcc7cf1ffc4332
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 10302583447
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0df00340f0d00fc700313c0c7c3f1fcff3303c0cff3f3c00000033c00c0f00031
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc3cf0c3f8fff2fffcb30fef03cbff32003c80f323c337f0cd3fcc80ff2
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 10302591447
noncomputable def c1999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcfcf00303ccc0f033c0000003000cc00333c0
noncomputable def c1999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0df0034f00d03c34000d000c700313c0c7000d
noncomputable def c1999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c1999tll c1999tlr
noncomputable def c1999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2c3ccbcf323fccbc0323fc340032c00c80f32
noncomputable def c1999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cfcc3f803cfc0f3fc3f2f03c803f2c0fc830fe
noncomputable def c1999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1999trl c1999trr
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249613) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1999t⟩
theorem c1999tll_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tll.values = true := by
  decide +kernel
theorem c1999tlr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tlr.values = true := by
  decide +kernel
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c1999tll c1999tlr (by decide +kernel) c1999tll_closed c1999tlr_closed
theorem c1999trl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999trl.values = true := by
  decide +kernel
theorem c1999trr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999trr.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1999trl c1999trr (by decide +kernel) c1999trl_closed c1999trr_closed
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249613) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 10302615447
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff8332ffc430d03cbf3100c7c3130f00003300fc03cf3cf1
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 10302623447
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff8332ffc430d03cbf3100c7c3130f00003300fc03cf3cf1
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 10302631447
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4f3c00c7c313300fc00000c003c00c3c
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03c8cfe3ff8032ffc400d0c34332
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 10302655447
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0f3c33d0cc80f230f00310000cc03f03c31
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 10302671447
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c33f20c3f80f3203cf7f032003c8f03d000c4f0310c0f00000fc00033c03c3f3f03d
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 10302695447
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313cf0031f0c4fc000000c03300c3c
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff8332f3c7ff10cf40f2
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 10302703447
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc7ff103c7c31fcc7cf13ff0f3c33f0fc00000cc030f0031
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f3c3f20cc80f233f83fd3ff4cfd0cf7f3df3f7ffd
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 10302711447
noncomputable def c2007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff8332ffc433d03cbf3100c7c3130f00003300fc03cf3cf1
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2007t⟩
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  decide +kernel
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 11646567447
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe0c0c0f2f3c7ff133f833100c7c3130f000003003c03cf3f31
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 11966567447
noncomputable def c2009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3ccfeffc40f23ffbc31fcc4f3c0000c3c00c7cf1
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2009t⟩
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  decide +kernel
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 12030567447
noncomputable def c2010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3ccfeffc40f23ffbc31fcc4f3c0000c3c00c7cf1
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2010t⟩
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  decide +kernel
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 12606567447
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff833303cbcf1ffc4cfe0cc4031f0c4c3c00000c03cf3f31
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 12734567447
noncomputable def c2012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330f3ccfeffc40f23ffbc31fcc4f3c0000c3c00c7cf1
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2012t⟩
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  decide +kernel
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 14142575447
noncomputable def c2013t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf00d003c830fe0c3f0003100003c0000c0f0f031
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2013t⟩
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013t.values = true := by
  decide +kernel
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 14142583447
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4031c0c4cfc0000c3cf0f3cfc
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe03c8cf2f3cbcfe
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 14142591447
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc037c0dc0c7c310034cfcf3f0c3c0000c00f0f0031
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfe0fff3ff33cbcf2c0c80f2c3c8cfe
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 14142615447
noncomputable def c2016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0340f233f80310000c3c33f3c31
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2016t⟩
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  decide +kernel
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 14142623447
noncomputable def c2017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ffcc0df0340f200c7c310000c3c33f000d
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2017t⟩
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  decide +kernel
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 14142631447
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0f230f8cfe00c7c310000c3c33f3c0d
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 14142655447
noncomputable def c2019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbc3d03cbcfef0c7cfc00c4c3c0003c0033f0c3d
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2019t⟩
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  decide +kernel
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 14142663447
noncomputable def c2020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe03c8cfe0ffc031f0c4cfc0000c3cf3f3c3d
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  decide +kernel
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 14142671447
noncomputable def c2021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef0c80f2f3f8c3d00c7c3133f0000f000c3cf3f3c3d
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2021t⟩
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  decide +kernel
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 14142695447
noncomputable def c2022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f40f233f80310000c3c33f3c31
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2022t⟩
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  decide +kernel
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 14142703447
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c310fc4ffc0000c3c33f0031
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f233fbffdf3f43fd3ff40f2
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 14142711447
noncomputable def c2024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f40f233f80310000c3c33f3c31
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2024t⟩
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  decide +kernel
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 14142719447
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3ffc3d00c7c3133f000030f3c3cf3f00f2
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 15422583447
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf0c700d33340310000c3cf0f3031
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfec3c8cf2f3cbcfe
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 15422623447
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe3f3430d33340f2f3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 15422655447
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe03c8cfe0fffc3133f7c3c0000c3c00c7cfd
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 15422663447
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe03c8cfe0fffc3d33f40310000c3cf0c7cfd
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 15422671447
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40310003c0030f3c31
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe03cbc3e33f8cff
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 15422679447
noncomputable def c2031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3f33fbcfe0ffccfdf3f40310000c3cf0c40f2
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  decide +kernel
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 15422695447
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f40f233f80310000c3c0ff3c31
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 15422703447
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c310fc4ffc0000c3c33f0031
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f233fbffdf3f43fd3ff40f2
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 15422719447
noncomputable def c2034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0f233fbc310000c3c00c4cfd
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2034t⟩
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  decide +kernel
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 16702567447
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff03c8cfe00c400030f3c31
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 18046567447
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f800f20c3f8f0fe000c4f03100003c0000c0f3f031
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ff00ffc33ff3cffcf0ff3c0fff03f0c3fff0ff
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 18110567447
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0c40f233c80310000c3cf0f3031
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc03f0ffcff
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 18366567447
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc03f0ffcff33fbc3103cbc3c0000c3c00c7cfe
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 18494567447
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe30fbc3e33fbc310000c3c00c40f2
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 18750567447
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3f80f233f80310000c3cf0c7c33
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 19134567447
noncomputable def c2041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3f80f233f80310000c3cf0c7c33
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2041t⟩
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  decide +kernel
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 20542567447
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff03cbcf1ffc4cfe0cc4031f0c4c3c00003c03cf3f31
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 21822583447
noncomputable def c2043tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b6695d5b10ed995756c49b6655d5b100039575694000000004031698000694000e0009a50003a575694
noncomputable def c2043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b700016cb5b8b00007156e2c0001c940002575281b4da0000a07167000028100000008a040768000489
noncomputable def c2043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669764105924) c2043tll c2043tlr
noncomputable def c2043trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9b7055d6365b36812bc553b7055d6365b3680abc553b700026cb66dc0009b2d01da02af154076812bc55
noncomputable def c2043trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6e2c02aeb3db36aeb19e2000004aea7db8b00059ba0000ba94e0b16980055b6000e00256d8076aeb19e2
noncomputable def c2043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c2043trl c2043trr
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2670395939629) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4aea55d409580ab001200140010000), (unpackWindows 10 3 5 0x26dc1db86e2d8b4e6d99db36cda03b40038000), c2043t⟩
theorem c2043tll_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tll.values = true := by
  decide +kernel
theorem c2043tlr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tlr.values = true := by
  decide +kernel
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669764105924) c2043tll c2043tlr (by decide +kernel) c2043tll_closed c2043tlr_closed
theorem c2043trl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043trl.values = true := by
  decide +kernel
theorem c2043trr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043trr.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c2043trl c2043trr (by decide +kernel) c2043trl_closed c2043trr_closed
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2670395939629) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 21822599447
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c334f3cd3cfc40ff13ffc400313c0c433fc00000303c0fff0f0f1
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffff3fffc0ff00fffc3ff0cff83ffe003c80ff20c3fbc03f
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 21822615447
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c7c31f3c4cfc0000c3c3cf0ffc
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff80f2f037ccdff343f2
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 21822623447
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7c31fcc7cf133f0ffc0000c3c3cf0031
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ffc0f20fc8cfefc37ccd3037c0d3c37fcd
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 21822631447
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7c31fcc7cf133f0ffc0000c3c3cf0031
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcf3e33f8ffe03c83f2fc37ccdff34c3e
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 21822655447
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3dfff0031f0c4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfef3f83fffff40f2f3f43fd3ff43f2
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 21822663447
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f1f0f4cfd3ff00310000c3c33f3c31
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffc3f23ff7ffd03c8cfe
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
noncomputable def c2050M : Machine 4 := unpackMachine4 21822671447
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff7c3d0fc4c3df3f4ffc00c4c3c0003c0033f3c31
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffccfef3f83f2f0c80f2f0f8ffe
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 21822679447
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd3c0c40ff13c3f43ffc00000303c0cff00031
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc03fffcffff03f003c80ff20c3fbf0ff
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 21822695447
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83ff03cbcfdfff43f20fc4031f0c4cfc0000c3c3ff3c3d
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 21822703447
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c310fc4ffc0000c3c33f0031
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f233fbffdf3f43fd3ff40f2
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 21822711447
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe03cbcfdfff43f20fc4031f0c4cfc0000c3c3ff3c3d
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 23102583447
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33700313c0c7c00d0cff3f3fc00000303ccc0f00031
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ff0c3fb30fe00ffcfff2003cbc0f203fcbfff2
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 23102599447
noncomputable def c2056tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbc6e0000a0400000022818de202aef90f78ae6bbe48de2b9aef90003812bbcc000eb9aef30f788000bbc0000000040000380026948de20002ef0f7880abbe4
noncomputable def c2056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x380095b601ee003e3480000045382000095cce080004d73382bc6e55ce8b407bcd73a2dbc6e00168b407b8009a2d01ee55ce8b6f1bcd73a2d
noncomputable def c2056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602697) c2056tll c2056tlr
noncomputable def c2056trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3de335cd77a378cd735de3de255cd77a37895735de000f35cd778f7880055de8de2001577807bcd798d201ee55e634af1b95798d2bc6f35e634800395735de
noncomputable def c2056trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf7a2e6bccf8de8b9af33ef1bae6b9c73de802af33e37a00abccf01ee02ae71ef1b80ab9c7000004ae67c0002e6b99f3de80001e9c07bae6b9c7
noncomputable def c2056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437930813335) c2056trl c2056trr
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237197445330) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d732ae6b9ac09580ab001200140010000), (unpackWindows 6 3 5 0x2f1b80f78de27bc40038000), c2056t⟩
theorem c2056tll_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tll.values = true := by
  decide +kernel
theorem c2056tlr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tlr.values = true := by
  decide +kernel
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602697) c2056tll c2056tlr (by decide +kernel) c2056tll_closed c2056tlr_closed
theorem c2056trl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trl.values = true := by
  decide +kernel
theorem c2056trr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trr.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437930813335) c2056trl c2056trr (by decide +kernel) c2056trl_closed c2056trr_closed
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237197445330) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 23102615447
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4031f0c4cfc0000c3c3cf0ffc
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff80f2f037ccdff343f2
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 23102623447
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff10037c31fcc7cf133f0ffc0000c3c3cf0031
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f233f8ffef337fcdf034f0dfc340f2
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 23102631447
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f037c31fcc7cf133f0ffc0000c3c3cf0031
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff0fc8c3ef337fcd03c8f3e
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 23102655447
noncomputable def c2060tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3812bac49d6602aeaf0f59adebabc9d66b7aeaf0f5980006a4000000004027598000694000e0009a50f5980ababc
noncomputable def c2060tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1eaf5be6b407a956f9adacea55be6b6b3a80059adacda0000a04000000228101da000122407a80099ad
noncomputable def c2060tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 987675332) c2060tll c2060tlr
noncomputable def c2060trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2759956f5d6000e00256d8003956f5d63d6655bd758f5980055b600000114e0800025713820000f5c4e0a75980055b6
noncomputable def c2060trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaceab7adf3eb3a80ab7cf01eab7adf3c0002deb89f3d66f5bd75a759bd6f5d6000004ae27c07a80ab7cf
noncomputable def c2060tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1003943382) c2060trl c2060trr
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970705394093) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3d6f2adeb7ac09580ab001200140010000), (unpackWindows 6 3 5 0x2b3a80f59d667acc0038000), c2060t⟩
theorem c2060tll_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tll.values = true := by
  decide +kernel
theorem c2060tlr_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tlr.values = true := by
  decide +kernel
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 987675332) c2060tll c2060tlr (by decide +kernel) c2060tll_closed c2060tlr_closed
theorem c2060trl_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060trl.values = true := by
  decide +kernel
theorem c2060trr_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060trr.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1003943382) c2060trl c2060trr (by decide +kernel) c2060trl_closed c2060trr_closed
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970705394093) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 23102663447
noncomputable def c2061tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e6e0001e94000000228101da0001226fbb8000795000f19af3533778000281000000004000038002694000e04af3537778000281
noncomputable def c2061tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbeee02c773737dce33bc5ddf738cef14f9b80b1dcdddf60016f1737d9633bc501f258ceeb407cce33badcdf60016f1777d9633bc5
noncomputable def c2061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33420254125) c2061tll c2061tlr
noncomputable def c2061trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e6e58ce3bafbb80058be000e58cd798003ce335e6000135d4e0800380095b6beef19c77340000045382000095d4e08f9b80058be
noncomputable def c2061trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xddf719c677f77d80b19df01f319c677f37dc6719df000119aea7c07c80b19df3e6f38ce3bafbbce338ee000004aea7f37d80b19df
noncomputable def c2061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3280170334446) c2061trl c2061trr
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072607731149) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x271996338ce202c6335812b001200140010000), (unpackWindows 7 3 5 0x1bbef37d80f9beee7cdc0038000), c2061t⟩
theorem c2061tll_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tll.values = true := by
  decide +kernel
theorem c2061tlr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tlr.values = true := by
  decide +kernel
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33420254125) c2061tll c2061tlr (by decide +kernel) c2061tll_closed c2061tlr_closed
theorem c2061trl_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061trl.values = true := by
  decide +kernel
theorem c2061trr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061trr.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3280170334446) c2061trl c2061trr (by decide +kernel) c2061trl_closed c2061trr_closed
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072607731149) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 23102671447
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf203fc8f0fd3cff4fffd0fff0003100000303c0cff0f031
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcf0ff00ffcf3fffcff83ffe0c3fbf0fe0cffbfffe
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 23102695447
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ffc0f2f3f7ffd0fc8031f0c4cfc0000c3c3ff3c3d
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 23102703447
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c310fc4ffc0000c3c33f0031
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f233fbffdf3f43fd3ff40f2
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 23102711447
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff0fcbffd03c8cfef0f4031f0c4cfc0000c3c3ff3cfd
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 24766567447
noncomputable def c2066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3ff33fbff103c8ffefcc4031f0c4c3c00003003cf3cf1
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2066t⟩
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  decide +kernel
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 24830567447
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3ff33fbff103c8ffefcc7c310cc4f3c0000c3c00c7cf1
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 25406567447
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff83f303cbcf1ffc4cfe0cc4031f0c4c3c00003c03cf3f31
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 20494575467
noncomputable def c2069tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000c0c3033000003000f003f00
noncomputable def c2069tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4c31f0c7f3c30f3c3c3cf0031
noncomputable def c2069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15552) c2069tll c2069tlr
noncomputable def c2069trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbf0df0c830dfcc4c0df034f0d
noncomputable def c2069trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cffccef3c80ce333803f
noncomputable def c2069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2069trl c2069trr
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2069t⟩
theorem c2069tll_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tll.values = true := by
  decide +kernel
theorem c2069tlr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tlr.values = true := by
  decide +kernel
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15552) c2069tll c2069tlr (by decide +kernel) c2069tll_closed c2069tlr_closed
theorem c2069trl_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069trl.values = true := by
  decide +kernel
theorem c2069trr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069trr.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2069trl c2069trr (by decide +kernel) c2069trl_closed c2069trr_closed
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 21774575467
noncomputable def c2070tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f10fff000313c0c4303c00003c000fc00033fc
noncomputable def c2070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf23ffc4f00d3c0c80ff100fc433f13cfc43ff1
noncomputable def c2070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2070tll c2070tlr
noncomputable def c2070trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f03f383fce3ff3833ce0c338f0ce00f38f3ce
noncomputable def c2070trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03ff003fcc0fff03fcc3ff
noncomputable def c2070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c2070trl c2070trr
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2070t⟩
theorem c2070tll_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tll.values = true := by
  decide +kernel
theorem c2070tlr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tlr.values = true := by
  decide +kernel
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2070tll c2070tlr (by decide +kernel) c2070tll_closed c2070tlr_closed
theorem c2070trl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trl.values = true := by
  decide +kernel
theorem c2070trr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trr.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c2070trl c2070trr (by decide +kernel) c2070trl_closed c2070trr_closed
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 1310575467
noncomputable def c2071tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16fa66d9b3000299b66cc0efa66d9b303be91b66cc16fa0111b3000291b66cc16fa46d9b3000280446cc16f90000408000e0009e516f5800010000000000400ef580001003be40001020efa0111b30
noncomputable def c2071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x88db344077a236cd101de0022324077800292d7ade000a4b5eb780088c95bd76cd9f90003db367e43bd76cd9f90ef5a2367e45bd60021f10003a2367e45bd688d9f900000002281
noncomputable def c2071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027973613508) c2071tll c2071tlr
noncomputable def c2071trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bd71b658f96f5c6d963e5bd604458f8003811163e3bd604458f8003c6d963e01de000162800046d938200019b64e09eb7db36cd100016cdb344077db36cd100000114e09eb780005a2
noncomputable def c2071trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1df6cb28bdeb7db2ca2f01de88b28bc000222ca1f00016cb287deb7a22ca2f01df9b65768077c6d95da7adf1b6576807781115da3bd79b658f96f5e6d963e7ade0445769eb7e6d95da
noncomputable def c2071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047369278) c2071trl c2071trr
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110878084305) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdb31b66d9b2236022200200010000), (unpackWindows 6 3 5 0x1eb780ef5bd677ac0038000), c2071t⟩
theorem c2071tll_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tll.values = true := by
  decide +kernel
theorem c2071tlr_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tlr.values = true := by
  decide +kernel
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027973613508) c2071tll c2071tlr (by decide +kernel) c2071tll_closed c2071tlr_closed
theorem c2071trl_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071trl.values = true := by
  decide +kernel
theorem c2071trr_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071trr.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047369278) c2071trl c2071trr (by decide +kernel) c2071trl_closed c2071trr_closed
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110878084305) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 2590575467
noncomputable def c2072tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc430fc3c3f3f0fc0c0f0f03c00003c000fc003f03c
noncomputable def c2072tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032f03c4f00dfc03400f1f00c4f031fc0c4c0f1
noncomputable def c2072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2072tll c2072tlr
noncomputable def c2072trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc038f3f2fcfc8f00efc3c803f2003c830f23c3c833f2
noncomputable def c2072trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f00c3c330f3cc3cf00f3c33bf0ce0c03ff00f
noncomputable def c2072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2072trl c2072trr
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2072t⟩
theorem c2072tll_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tll.values = true := by
  decide +kernel
theorem c2072tlr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tlr.values = true := by
  decide +kernel
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2072tll c2072tlr (by decide +kernel) c2072tll_closed c2072tlr_closed
theorem c2072trl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072trl.values = true := by
  decide +kernel
theorem c2072trr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072trr.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2072trl c2072trr (by decide +kernel) c2072trl_closed c2072trr_closed
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 3870575467
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce00c3cf00d3c0c800f20c0f0003100003c000fc000f031
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 7710575467
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f03c3cf3303c0c0fc303fcc0f0c03cc00ff003f00000003c00003003f300
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cce00c3c00f23f0c8f3320c338fc0d3cc34f3313c0c4fc313c034f032
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 8990575467
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f00031ff303f0c0f3300303cfcc03fc00f0c03f00000003c000f3003c0c0
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cce00c3c00f23f0c8f3320c338fc0d3cc34f331030c4fc313c034f032
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 10270575467
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4303c0f0f3ccc0f0303f0c0ff300330000c03c300f30000000f0003f000ff003f300
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c3383cce3ccc80c323f0c800f23cc340c0d3f034f331030c4fc313c034f032
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 14110575467
noncomputable def c2077tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3beb1446cc16fac511b303bea0446cc16fa8111b30002b1446cc16f90000408000e0009e516f5800010000000000400ef580001003be4000102000a8111b30
noncomputable def c2077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a04077800292d00311445160efc45114585bf1144516000c01114583bf00445160ef5a2287c45bd60021f10003a2287c45bd688a1f116fc0111458
noncomputable def c2077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027973613508) c2077tll c2077tlr
noncomputable def c2077trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de0001629eb780005a27ade88a2384000004538200011444e09eb7a236c55000088a23840002236c5501de0022325eb780088c901de88db154077a2288e1
noncomputable def c2077trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de88b2abdeb7a22caaf3bd714458f96f5c51163e000088b2a7cef5811163e5bd604458f9eb7c5115a27ade0445688077c5115a2000e04458f8003c51163e
noncomputable def c2077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32079156642) c2077trl c2077trr
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110842218797) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22888111445000200010000), (unpackWindows 6 3 5 0x1eb780ef5bd677ac0038000), c2077t⟩
theorem c2077tll_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tll.values = true := by
  decide +kernel
theorem c2077tlr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tlr.values = true := by
  decide +kernel
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027973613508) c2077tll c2077tlr (by decide +kernel) c2077tll_closed c2077tlr_closed
theorem c2077trl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077trl.values = true := by
  decide +kernel
theorem c2077trr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077trr.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32079156642) c2077trl c2077trr (by decide +kernel) c2077trl_closed c2077trr_closed
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110842218797) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 16670575467
noncomputable def c2078tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc034f0323c0c7f0313c034f03cfc0f3f00000003c0000c0f00031
noncomputable def c2078tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0ce00cfc333ffc3c830ce003c830f23c3c8f0ce
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2078t⟩
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tl.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tr.values = true := by
  decide +kernel
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 20510575467
noncomputable def c2079tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc303f30000303c0c0f3003fc0000003c000fc003c300
noncomputable def c2079tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcff0f0333cfccf3f03cf3303fcc00c0f03c3c
noncomputable def c2079tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c2079tlll c2079tllr
noncomputable def c2079tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f031ff3f000313c0c43cfc3c3f3f0fc033f0fcfc
noncomputable def c2079tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30dfc034fc0dff037f331ff0c403313ccc4f00d
noncomputable def c2079tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c2079tlrl c2079tlrr
noncomputable def c2079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2079tll c2079tlr
noncomputable def c2079trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f2fccc800f23c3cbfc323c0cbf0323f0c8f332
noncomputable def c2079trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e0f038fc0eff038f00e3f3cbfcf20c03bf00e
noncomputable def c2079trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2079trll c2079trlr
noncomputable def c2079trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f3f33bfcce000fff0cefcc3830ce3c3383cce
noncomputable def c2079trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f00cfc333f3ccfcfc3ffc0fc0c3f0f0fffc3f
noncomputable def c2079trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c2079trrl c2079trrr
noncomputable def c2079tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c2079trl c2079trr
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xfcf0c0), c2079t⟩
theorem c2079tlll_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlll.values = true := by
  decide +kernel
theorem c2079tllr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tllr.values = true := by
  decide +kernel
theorem c2079tll_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c2079tlll c2079tllr (by decide +kernel) c2079tlll_closed c2079tllr_closed
theorem c2079tlrl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlrl.values = true := by
  decide +kernel
theorem c2079tlrr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlrr.values = true := by
  decide +kernel
theorem c2079tlr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c2079tlrl c2079tlrr (by decide +kernel) c2079tlrl_closed c2079tlrr_closed
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2079tll c2079tlr (by decide +kernel) c2079tll_closed c2079tlr_closed
theorem c2079trll_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trll.values = true := by
  decide +kernel
theorem c2079trlr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trlr.values = true := by
  decide +kernel
theorem c2079trl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2079trll c2079trlr (by decide +kernel) c2079trll_closed c2079trlr_closed
theorem c2079trrl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trrl.values = true := by
  decide +kernel
theorem c2079trrr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trrr.values = true := by
  decide +kernel
theorem c2079trr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c2079trrl c2079trrr (by decide +kernel) c2079trrl_closed c2079trrr_closed
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c2079trl c2079trr (by decide +kernel) c2079trl_closed c2079trr_closed
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 23070575467
noncomputable def c2080tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf9ba22ccd4be6e88b3350f9b80087c4be6e0021f10003a22ccd43be40001022ef9000040800000000400ef58000100bbd600004000038002794
noncomputable def c2080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15654e0b37780088c900000114e08000459538201de000a4b7377800292d3e6ecab3352f9bb2accd400000008a0407780088c9
noncomputable def c2080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 992660692) c2080tll c2080tlr
noncomputable def c2080trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f9b811163e000f165599b37cd595bb2000e04458f8f9b811163e01f31656ecb37cc595bb2cdde000168807c8111bb2cdf20446ec807cd595bb2
noncomputable def c2080trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2cab2b7c07ca22cadfcdf288b2b7c07cb2acadfbe6f5655998000222ca9fbe6f1655998003d5956663e6f565599800032aca9f
noncomputable def c2080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072606828134) c2080trl c2080trr
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038410) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xab2b1654088b2ac445800200010000), (unpackWindows 8 3 5 0xcdf203e6f9b9f37cdde03bc0038000), c2080t⟩
theorem c2080tll_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tll.values = true := by
  decide +kernel
theorem c2080tlr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tlr.values = true := by
  decide +kernel
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 992660692) c2080tll c2080tlr (by decide +kernel) c2080tll_closed c2080tlr_closed
theorem c2080trl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trl.values = true := by
  decide +kernel
theorem c2080trr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trr.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072606828134) c2080trl c2080trr (by decide +kernel) c2080trl_closed c2080trr_closed
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038410) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 7742575467
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c000c7f3c0ffc03c3c00c0f3fc0003c03f00000003c000f3003cf00
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfe00f3c00f23f0c8ff320c3f8fc0d3fc34ff31030c4fc313c034f032
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 9022575467
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x78f27cad901e20022b64078a27cad9000156e0a04f1b4f93e3800000008a040788002b2d3c7f3e576d0003d5b88943c7e04576d0f1b000040800000000400f158000100000e000a250f1b0113e38
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf1fcf9376f0001cab707cf1f811376f01e3cab7f8a3fdf27c9d601e28ab7f8800022adc1f8ff6002275800381156c6000f3e55b18000370538201e3c9badf4000004538201e2000162a3fda27c9d6
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32382577533) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xe4f889f2adc4f95022b3e4c089f2ad455a00200010000), (unpackWindows 4 3 5 0x3c7e03c40038000), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32382577533) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 14142575467
noncomputable def c2083tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c037f00d3c0c7f0fc000c7f0310c3f0f03cfc0f3f00000003c0000c0f0f0fc
noncomputable def c2083tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00ffcf0fffc3fc33fffc3f830fe3c3f8f03efc0c800f2fc0f830ff
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2083t⟩
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tl.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tr.values = true := by
  decide +kernel
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 16702575467
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe00ffcf00d3c0c800f20c0f0003100003c000fc000f031
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 20542575467
noncomputable def c2085tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc03ff3f0fc0cff0f3fc03f00303c00003c000fc0003f3c
noncomputable def c2085tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8f00dfc034f0323c0c7f0313fff3fffc000c40f31
noncomputable def c2085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2085tll c2085tlr
noncomputable def c2085trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe3fff833fe3cffbf3fe0c3f8f0fe3cfc8fff2fc0fbf0fe
noncomputable def c2085trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c2085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c2085trl c2085trr
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2085t⟩
theorem c2085tll_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tll.values = true := by
  decide +kernel
theorem c2085tlr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tlr.values = true := by
  decide +kernel
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2085tll c2085tlr (by decide +kernel) c2085tll_closed c2085tlr_closed
theorem c2085trl_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085trl.values = true := by
  decide +kernel
theorem c2085trr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085trr.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c2085trl c2085trr (by decide +kernel) c2085trl_closed c2085trr_closed
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 21822575467
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00d03f34f0310fff0003103fc403fc0cff3f00000003c0000c0f00ffc
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc3fff3fff803ff0cffc33fe3cff830fe003c80ff23c3f83ffe
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 65799467
noncomputable def c2087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cb003c3cbc3203c8cf23034031c0c4c3c0003c00f0f3c0d
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  decide +kernel
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 385799467
noncomputable def c2088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003f037c3203c80310037c000000c0030f0c0d
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2088t⟩
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  decide +kernel
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 8257799467
noncomputable def c2089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340313034c3c0003c0000f3c3c
noncomputable def c2089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc03f0c80f2c00fc03
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2089t⟩
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089tl.values = true := by
  decide +kernel
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089tr.values = true := by
  decide +kernel
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 9537799467
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc03000f003f00fc323037c0d00c4000f000c3c00340f2
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 792199467
noncomputable def c2091tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf0333ccccf3303c00003f0000c0f3f03c
noncomputable def c2091tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc4c331f0cc40331000c70031cc0c70331
noncomputable def c2091tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c2091tlll c2091tllr
noncomputable def c2091tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cbf30d3c0cb330df0c34330d3cc37030dfc034030dcc034f331fccc4300d3c034c30d
noncomputable def c2091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c2091tll c2091tlr
noncomputable def c2091trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3338c0cef0338fcf20f3cb3cf2ff3c8ccf2033cb0cf23c3cb00f2303cbc0f2fc3cbccf2
noncomputable def c2091trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33cf0cf3333cfc0f3c03ccc0f3033cfc033ff338c033cf338cccef33383cce3f33800f3
noncomputable def c2091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199886) c2091trl c2091trr
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2091t⟩
theorem c2091tlll_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlll.values = true := by
  decide +kernel
theorem c2091tllr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tllr.values = true := by
  decide +kernel
theorem c2091tll_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c2091tlll c2091tllr (by decide +kernel) c2091tlll_closed c2091tllr_closed
theorem c2091tlr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlr.values = true := by
  decide +kernel
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c2091tll c2091tlr (by decide +kernel) c2091tll_closed c2091tlr_closed
theorem c2091trl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trl.values = true := by
  decide +kernel
theorem c2091trr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trr.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199886) c2091trl c2091trr (by decide +kernel) c2091trl_closed c2091trr_closed
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 795399467
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0df034c31303430d00c4c3cf0f0cc00003c00f303031
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c33bcf2033b033c3cbf3203cb332f0c83323cc8cf2
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 827399467
noncomputable def c2093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cbc3203c8c0dc0c4c31f037ffcf3f0ffcf0f0000f000c3c33f0031
noncomputable def c2093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333ffbffe0ff8cfef3fb3fe03fbff2f0fb3f2f3c83f23fcb0fe
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2093t⟩
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tl.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tr.values = true := by
  decide +kernel
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 3777799467
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdf0c8c0df0340cdf0f00310003c0030f3031
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3c00f0f3f3cfc0cccf3c3c8cf2f3cbcf3
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
