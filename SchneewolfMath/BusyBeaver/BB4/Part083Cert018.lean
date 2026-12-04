import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c2050M : Machine 4 := unpackMachine4 14879959207
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4c3df0f433df3000310003c003303c31
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc3f3f0fc33ff0cccf303c8ccef33bcf3
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 14889559207
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3f0ffcfe03c8cfef0ccc3df0f40310003c00f0c4cfd
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 14895959207
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3f0ffcfe03c8cfef0ccc3df0f40310003c00f0c4cfd
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 21251159227
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31300c4cf0c0c3303ccc03f030fc0000030000c0f00c00c
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3f00ffc3cf200fccf03f003c830f233cc430fd0f3f40cf2
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 21251159327
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f03c83f3f0fc031000030c3330cfd
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 21251159387
noncomputable def c2055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffcfc0f20fcfc3f00c433100000c03330cfd
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2055t⟩
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  decide +kernel
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 21251159487
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f03c83f300c400033f0cfd
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 21251159527
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0fccffd03cbc3f0cc4ffc00c4cfc00003c00ff0cfd
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 21251159547
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f133f4ffc0000cfc0ff0031
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f03c83f20fcccff
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 21251159587
noncomputable def c2059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fc0f20fcff3f33f40310cc4cfc00003c03ff0ffd
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2059t⟩
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  decide +kernel
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 22531159207
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xfcfc3f33f400000c40f2
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 25091159207
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0f20fcccfd00000313ff7c3f
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 806375267
noncomputable def c2062tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc333cc00c033300ccc3000cc00000330000c3003cc0
noncomputable def c2062tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d000c40331300f433cc0c33330cc00f3333cc
noncomputable def c2062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c2062tll c2062tlr
noncomputable def c2062trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c800f2303c80cf20f3f4fcfd30cf430fd3c3f4c032
noncomputable def c2062trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3cc3cc03f30cfccccfe003f8c0fe033f830f3
noncomputable def c2062tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c2062trl c2062trr
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2062t⟩
theorem c2062tll_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tll.values = true := by
  decide +kernel
theorem c2062tlr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tlr.values = true := by
  decide +kernel
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c2062tll c2062tlr (by decide +kernel) c2062tll_closed c2062tlr_closed
theorem c2062trl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062trl.values = true := by
  decide +kernel
theorem c2062trr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062trr.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c2062trl c2062trr (by decide +kernel) c2062trl_closed c2062trr_closed
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 771175427
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c83f3f0f403130f4cfdf3f00fc33f0c3c0003c00f0f03fc
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 777575467
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0fcccfd0cf733d03c80310cc4cc000000c00ff303d
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 3331175487
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3333ccfd0cf733d03c80310cc4cc000000c00ff303d
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 774391427
noncomputable def c2066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f303c8c3d33f40ce00c4c3c03f3c000000c0000f003d
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2066t⟩
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  decide +kernel
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 806391427
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f3f83fe03f8cfd03c8cfe30f4cfc00c4c3c0003c00f0f3c3d
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 2051199287
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3003ccfd00000cc00c40f2
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 14851199227
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8cfdf3f40f2f330031000300c3333031
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3f3c83f3cfcfff3
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 8518247227
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c30ce00fcc00f2030c4cc310c3c8003130030cc0c03c000000c00030c00c3c00c031
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 9798247227
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc40031300c4c00c000030000c0f00cf0c
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c3cce00fcc3cf2003c830f2033c830ce
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 21318247227
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03130030cf0c000c40fc0000030000c0f030fc0
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0c3383cce00fcc0cf233cc400f20c3c83cf2
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 22598247227
noncomputable def c2073tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x394929b9e6ca4b99db6992d2e676da64a4b805369925ca373b934946cdcee4d2d2e014da649728002a4d394900005288da400014a009b0002914000000004013690000508026cdcee45251b000a934
noncomputable def c2073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x48045b1e00000114e080006765382026cdcedb2651b000a6c99728dcedb2651b373b6c997280029b2400000022810000dceca053696db9e6c8da4a6e79b39496db9e6c8da5b6e79b009b000a6c9
noncomputable def c2073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1333899533932) c2073tll c2073tlr
noncomputable def c2073trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8a7483a4a39db736ad28e76dcdab4a20537368004814dcdaa4a20537368004e76dcdaa4b99db5f4a92e014d7d2b4b80535f4a928e76db3ea4a20536cfad28814db3eb4a39db6cfad2e676d7d2
noncomputable def c2073trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4da5b6be3ce3696daf8f38da4a6be3cf94929af8f34da4a6be3cf9496daf8f34da5b6e771e36929b9dc7e525b6e771f94929b9dc70000a6e769c0006db9da74da4a6e771e3696db9dc7
noncomputable def c2073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 113931395) c2073trl c2073trr
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316379422) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b9dedb953739db40a6800aceca01140010000), (unpackWindows 12 3 5 0xb4b9497251b013697291b493697292b4a349440048000), c2073t⟩
theorem c2073tll_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tll.values = true := by
  decide +kernel
theorem c2073tlr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tlr.values = true := by
  decide +kernel
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1333899533932) c2073tll c2073tlr (by decide +kernel) c2073tll_closed c2073tlr_closed
theorem c2073trl_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073trl.values = true := by
  decide +kernel
theorem c2073trr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073trr.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 113931395) c2073trl c2073trr (by decide +kernel) c2073trl_closed c2073trr_closed
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316379422) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 838247247
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f3fc33830ce3c33803f3303cb0031003cbc00c00000c00c000c7c0f2
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 838247267
noncomputable def c2075tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031f00300031c00c7000c00000c00000030c00c
noncomputable def c2075tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcef03c8300ecc03b00f2000cb0032003c8c0f2
noncomputable def c2075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c2075tll c2075tlr
noncomputable def c2075trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3fc33800f3c03cf30ce3033bc0ce0c338f0ce
noncomputable def c2075trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c2075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c2075trl c2075trr
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2075t⟩
theorem c2075tll_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075tll.values = true := by
  decide +kernel
theorem c2075tlr_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075tlr.values = true := by
  decide +kernel
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c2075tll c2075tlr (by decide +kernel) c2075tll_closed c2075tlr_closed
theorem c2075trl_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075trl.values = true := by
  decide +kernel
theorem c2075trr_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075trr.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c2075trl c2075trr (by decide +kernel) c2075trl_closed c2075trr_closed
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 2) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 8518247287
noncomputable def c2076tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9866cc74c00299b31d3000a673663802607b31d3000a1ecc74c02607cd98e000a1f36638000000004000980002714026003d98e00986736638
noncomputable def c2076tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8396001f368004804581e0013664e0780005993a2683960000e08000004538200127b32704004e6cc9c100019b327440005993382
noncomputable def c2076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2076tll c2076tlr
noncomputable def c2076trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13070007b2f4c1c03e6cbc00008a74830000c99d20d307000058ba3967ce736a0e5e739cda839603e736a8e580f9cda83967ce736a8e5e739cda
noncomputable def c2076trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x51d9cd96cd3071f365b3051c7cd96cd30767365b3051d9ce6cbd30700f65b34c1c7ce6cbc1471f39b2f4c1d9ce6cbc14700f65b3
noncomputable def c2076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87779416879) c2076trl c2076trr
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810385038554) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x67393e7203e739b1f3601ed664f3661ecc000e01140010000), (unpackWindows 6 3 5 0xa0130051c98380048000), c2076t⟩
theorem c2076tll_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tll.values = true := by
  decide +kernel
theorem c2076tlr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tlr.values = true := by
  decide +kernel
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2076tll c2076tlr (by decide +kernel) c2076tll_closed c2076tlr_closed
theorem c2076trl_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076trl.values = true := by
  decide +kernel
theorem c2076trr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076trr.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87779416879) c2076trl c2076trr (by decide +kernel) c2076trl_closed c2076trr_closed
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810385038554) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 9798247287
noncomputable def c2077tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x228100000d36fa2817ca1800002854943b2000fa8344ca1800002854eca18000028544c9f2000fa8347c9f2000fa83400132000028140000000000100943b20000010000132d36fa814ec9f2000fa834
noncomputable def c2077tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xeca1d0000091e000090004591e000006df453828620b0000038200000000453827ca1d0000091e7ca1d00002ac9eca1d00002ac9eca18000fa6c14ca18000fa6c17ca18000fa6c14ca1d00002ac94ca0b00000382
noncomputable def c2077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1314261018305) c2077tll c2077tlr
noncomputable def c2077trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x8a748300000be8a748393e5000055c768765001f4dbe20265000055c768765000055c764ca1d01f4d95e0265001f4dbe293e4f01f4d95e0000901f4dbca0264f01f4d95e8764f01f4d95e93e5001f4dbe2
noncomputable def c2077trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x8765000007eeb026503e9b7eebec9f23e9b77c3943b23e9b77c393e5000007eeb001323e9b77c34c9f23e9b77c30265000007d2f943100000058b000003e9b7d279431000007d2f7c9f23e9b77c3
noncomputable def c2077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42125039240587) c2077trl c2077trr
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 40499435806) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0xd36fa000fa3e9b701f4d000076df45000450000200000), (unpackWindows 20 4 5 0xeca1d7ca1d4ca1deca187ca184ca18943b2ec9f27c9f24c9f200132943108765093e50026508764f93e4f0264f0000900000), c2077t⟩
theorem c2077tll_closed : every (GhostNGram.checkLocal c2077M c2077S 3) c2077tll.values = true := by
  decide +kernel
theorem c2077tlr_closed : every (GhostNGram.checkLocal c2077M c2077S 3) c2077tlr.values = true := by
  decide +kernel
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 3) c2077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1314261018305) c2077tll c2077tlr (by decide +kernel) c2077tll_closed c2077tlr_closed
theorem c2077trl_closed : every (GhostNGram.checkLocal c2077M c2077S 3) c2077trl.values = true := by
  decide +kernel
theorem c2077trr_closed : every (GhostNGram.checkLocal c2077M c2077S 3) c2077trr.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 3) c2077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42125039240587) c2077trl c2077trr (by decide +kernel) c2077trl_closed c2077trr_closed
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 3) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 40499435806) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 14918247287
noncomputable def c2078tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cef03c830cec03cb3032003c8c0f2c00c7300c000c7c00c00000c00c0c0303032
noncomputable def c2078tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffc03fcc0fffcfcf33f33cfcc00fff0fcf03f330fccc033fc33b003300fcc33f3
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2078t⟩
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tl.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tr.values = true := by
  decide +kernel
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 21318247287
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd4120000e0a4e5800038200000008a040049f2cac9b3967cb2ba5cbd00f9640002c7cb1d51cbd000081c000000004000990002714026403e58e2ceb1f2c754
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x59c03e56cdd6700f95b34c9c000162d7a80007ca74c9c001f2bece58007d665ea0000120c1676595b2e001201164780006595b26759d9656cb800008a7483
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7c9f2c000e01140010000), (unpackWindows 11 3 5 0xe5eaceb00160264bd41d6702ce4c9d672c0048000), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 22598247287
noncomputable def c2080tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ea53820012011607809836776b983960000e08000004538200000008a0400036752810000000040009800027140260d9d5c5009800f56b9
noncomputable def c2080tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c1d76cef5c0005db3aa74c1c001eabd30755b3bd70001529d20d307000058b00127ab6708004ceed9c20000229d20c00055b3aa7
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290426398) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6ceed9d407addb3ab673bb4f5680079d4a01140010000), (unpackWindows 4 3 5 0x26098380048000), c2080t⟩
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tl.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tr.values = true := by
  decide +kernel
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290426398) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 838255327
noncomputable def c2081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233380310000c00c03000d
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2081t⟩
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  decide +kernel
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 838263327
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233380310000c00c03000d
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 838271327
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333380f3303803203c80ce30c700c00c4c000003000003000d
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 838295327
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233380310000c00c03000d
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 838303327
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233380310000c00c03000d
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 838311327
noncomputable def c2086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333380f3303803203c80ce30c700c00c4c000003000003000d
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2086t⟩
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  decide +kernel
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 838335327
noncomputable def c2087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233380310000c00c03003d
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2087t⟩
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  decide +kernel
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 838343327
noncomputable def c2088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0fcc03d03c80cec0300310000c000030c31
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2088t⟩
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  decide +kernel
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 838375327
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0fcc33100f40f2c03330c0000c000300031
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 838383327
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03c80f100f43f2cf3330cc330f000000c00c030031
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 838391327
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233380310000c00c03003d
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 838399327
noncomputable def c2092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303380f23038cce30c700c00c4c000003000003003d
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2092t⟩
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  decide +kernel
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 838247347
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c80ce3338031000000cc030c31
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 8518247367
noncomputable def c2094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f233383f3cc300310000300c030c32
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2094t⟩
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  decide +kernel
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 9798247367
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f233383f300c4331000300ccc30c32
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 21318247367
noncomputable def c2096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f383f303c8c323cc8cce00c70cccf3300c00003c0cc30331
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2096t⟩
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  decide +kernel
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 22598247367
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f383f30fc8f3203c8cce0fc73cc00c730c000300cc330c32
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 8518247387
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803130c830c0000300c03330c
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f3033c033fcc80f23338c33
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 21318247387
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc80f200c4331f0cb0cc0f3300c00003c0cc333cc
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ccc3f333fcfce30cfff2f3c8ff23338333
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 838263427
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2c00c4c00df0037c03c000033000300f00031
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcc33f33cfcff0cef03c830ce3c33803f3
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 838271427
noncomputable def c2101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300310c0c4c03cf00f00031cc000003c00000c0000c003003c
noncomputable def c2101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c800f2c03c8c0f2f0034003200037000d300370032
noncomputable def c2101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c2101tll c2101tlr
noncomputable def c2101trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf30ce3c33bf0ce3033bc0cecc03800cec033830ce
noncomputable def c2101trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3c0fccc3f3303cfc0f300fcfc3f3
noncomputable def c2101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c2101trl c2101trr
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2101t⟩
theorem c2101tll_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tll.values = true := by
  decide +kernel
theorem c2101tlr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tlr.values = true := by
  decide +kernel
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c2101tll c2101tlr (by decide +kernel) c2101tll_closed c2101tlr_closed
theorem c2101trl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trl.values = true := by
  decide +kernel
theorem c2101trr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trr.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c2101trl c2101trr (by decide +kernel) c2101trl_closed c2101trr_closed
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 838295427
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc00d003c830ce300f00031000003000cc000000d
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 838303427
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce00fcc00f200034c00d00338c03c000c73000000003000000f03031
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 838335427
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc00f20c3380031000033000300f0c03d
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 838343427
noncomputable def c2105tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4c03cf00f0003c000003000cc003003c
noncomputable def c2105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cbc03d003cb003d0c0c73031000f4c03d
noncomputable def c2105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c2105tll c2105tlr
noncomputable def c2105trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33830cecc338c0cef03c800cec033bc0ce
noncomputable def c2105trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c2105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2105trl c2105trr
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2105t⟩
theorem c2105tll_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tll.values = true := by
  decide +kernel
theorem c2105tlr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tlr.values = true := by
  decide +kernel
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c2105tll c2105tlr (by decide +kernel) c2105tll_closed c2105tlr_closed
theorem c2105trl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trl.values = true := by
  decide +kernel
theorem c2105trr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trr.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2105trl c2105trr (by decide +kernel) c2105trl_closed c2105trr_closed
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 838375427
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33c0f3033cc0300f330c00000330000c3000cc0
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3033c830ce0f338c33d00cc4c03d00cf400f2
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 838383427
noncomputable def c2107tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cf8800a8b48c6200014a0167800a8b493e2002a2d2cf8800052800000000401327800050802640009e51f188000528
noncomputable def c2107tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x167a9ad8b47c6205362d2318814d8b44c9ea6b62d24f8814d8b48c62002a2d1327814d8b4059e05362d2cf8814d8b4
noncomputable def c2107tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136880490676) c2107tlll c2107tllr
noncomputable def c2107tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2318b5ad8b493e2d6b62d2cf8b5ad8b47c62d6b62d1327b5ad8b4b3e2a6b62d1f18a9ad8b48c62a6b62d0167b5ad8b4
noncomputable def c2107tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x264a6b5af4099000a6bd002c0535af400b35ad7d40264a6b5f5000b29ad7d40264d6b5f500000002281
noncomputable def c2107tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2954155988) c2107tlrl c2107tlrr
noncomputable def c2107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540651075764) c2107tll c2107tlr
noncomputable def c2107trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x167814d6c57c620029b16318800a6c54c9e0535b164f8800a6c50264d6b5af400b35ad6bd059e0029b16cf8800a6c5
noncomputable def c2107trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c62a6b5b164f8a9ad6c5b3e2a6b5b15327a9ad6c5b3e20535b15f18814d6c58c620535b14167a9ad6c5
noncomputable def c2107trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540608739013) c2107trll c2107trlr
noncomputable def c2107trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29adad98c62d6b5b14004814dac90012d6b6b26cf8b5ad6c54c9ed6b5b14167b5ad6c593e2d6b5b15f18b5ad6c5
noncomputable def c2107trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xda9d20c00035b5b260000229d20c004b5b591e00000114e0800035b53820012011647800029b5b26
noncomputable def c2107trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56285913) c2107trrl c2107trrr
noncomputable def c2107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411802056389) c2107trl c2107trr
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996491965) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6b6ad6b54d6814d001401140010000), (unpackWindows 10 3 5 0xb01328c62f8c6cf8c9f1059e993c0048000), c2107t⟩
theorem c2107tlll_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tlll.values = true := by
  decide +kernel
theorem c2107tllr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tllr.values = true := by
  decide +kernel
theorem c2107tll_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136880490676) c2107tlll c2107tllr (by decide +kernel) c2107tlll_closed c2107tllr_closed
theorem c2107tlrl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tlrl.values = true := by
  decide +kernel
theorem c2107tlrr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tlrr.values = true := by
  decide +kernel
theorem c2107tlr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2954155988) c2107tlrl c2107tlrr (by decide +kernel) c2107tlrl_closed c2107tlrr_closed
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540651075764) c2107tll c2107tlr (by decide +kernel) c2107tll_closed c2107tlr_closed
theorem c2107trll_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107trll.values = true := by
  decide +kernel
theorem c2107trlr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107trlr.values = true := by
  decide +kernel
theorem c2107trl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540608739013) c2107trll c2107trlr (by decide +kernel) c2107trll_closed c2107trlr_closed
theorem c2107trrl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107trrl.values = true := by
  decide +kernel
theorem c2107trrr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107trrr.values = true := by
  decide +kernel
theorem c2107trr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56285913) c2107trrl c2107trrr (by decide +kernel) c2107trrl_closed c2107trrr_closed
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411802056389) c2107trl c2107trr (by decide +kernel) c2107trl_closed c2107trr_closed
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996491965) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 838399427
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc03f3003c8f00e0c33800313c0c7300000003c000300f0c03d
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 838247447
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c800cec03cb3031003c8c0f2c00c7c03c000c7003c00000003c300f03031
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfccc3f3f0fcf33f300fccf0cefc33830ce3033bc0cecc33b03f3
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 9798247467
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf20c3cb30f2cc0c80f310fcc400f2000c40f3c33cf0033c00000c03c30cf03331
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf00f3c03f33033cc3cf0333b3ff20c33b33f2cf3c833f20ffc83cce
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 22598247467
noncomputable def c2111t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3303fc00f20c3380fce000c433f100000c03c00ff33032
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2111t⟩
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  decide +kernel
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 8518247487
noncomputable def c2112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2000c4f0313c0c8033c00003c000300f0c33c
noncomputable def c2112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33c03f30c33c30f30c33b30cecc0cf30f3
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c2112t⟩
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tl.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tr.values = true := by
  decide +kernel
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 14918247487
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3ff30ff3c3fc03f3cc0cff0330c3fc00f23c0cbf032fc0f00000300f0f03c000c430ce
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 21318247487
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30ff0c33b303300fcc00313c0c803fc00000c03c30ff000f2
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 838255527
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0fcc3310c340f2c0f333c00000c03300031
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 838263527
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03c83f10c343f200c70fccff0fc00000cc0c0f00f1
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 838271527
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233380310000cc0c0f030d
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 838279527
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c00c403cc0f033c03030c00003000cc00cc0
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce33380f303c8c0e0cc4f310c34f0e
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 838295527
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c340f2333b33c0000cc0c0f0031
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 838303527
noncomputable def c2120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c340f2333b33c0000cc0c0f0031
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2120t⟩
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  decide +kernel
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 838311527
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c00c403cc0f033c03030c00003000cc00cc0
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf0e0338cce00c80f20cc4f310c34c0e
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 838335527
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233380310000cc0c0f033d
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 838343527
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc3f0303c0000cc00f0333c
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333383ce3f3833d0cc4cf13fc40f2
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 838359527
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c7c31ccf303c0cf0031f3030c033033000003000030003c
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f3f3380ce3338cf3f03bf3d03c833d3cc7f313cf7f0e
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 838375527
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0fcc3310cf40f2c0f333c00000c03300031
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 838383527
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03c80f10cf43f2cff333cc3f0fc00000cc0c0f0031
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 838391527
noncomputable def c2127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cf40f2333b33c0000cc0c0f0031
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2127t⟩
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  decide +kernel
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 838399527
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c00c403cc0f033c03030c00003000cc00cc0
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce33380f303c8c0e0cc4f310cf4f0e
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 838247547
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3ce3f383f23fc40f23338cf1cff0031c3f0000c0f00fc0ff03f1
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 8518247567
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf3338cf23fc8fce00c70fccff303c0000300ccf00f2
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 9798247567
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf3338cf23fc8fce0cc73fc00c733c000303cc3f00f2
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 21318247567
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f383f33fc80f233c8cce00c70fccff303c00003c0ccf0331
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 22598247567
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff33383f23fc8fce03c80310fc70fc000303ccff0cf2
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 838247587
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c31f0c703c000300000f0031
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cfccef0380ce33380f3
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 4681455207
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33b0f233cbcf2003700d0000031c0c40f2
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff3333bcce0fcfff3
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 5961455207
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33b0f233cbcf2c034c320000031c0c40f2
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfffcc00f0fcf3f33fcc0cf
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 8521455207
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c30ce00fcc00f230034cc0d0c3c80c31000c4c03103c000000c00030c00c3c00cc31
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 9801455207
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300340f3133cc40031000030000c0f00c031
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c3cce00fcc3cf2003c830f2033c830ce
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 11081455207
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc8cff130034c031000030000000c4c3f1
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c03f300f3c30ce0c3c83ff20fc380cf3
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 12361455207
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf03ccc3ff20c33803f30c3c8c00d003c80031000030000300c433f2
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 17481455207
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccec3c8cf2f3cb00d0000031c0c40f2
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 18761455207
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33b0f233cbcf2c037c320000031c0c40f2
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 21321455207
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf31000c4c03103cc40fc0000030000c0f030fc0
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0c3383cce00fcc0cf233c3400f20c3c83cf2
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 841463207
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f3fc33830ce3c33803f3303cbc00d003cb003100000003130037c0f2
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 2) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 8521471207
noncomputable def c2145tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15c4ac9400057022810260000985409857026150013bae25020f80000281000000004000006eb810000125ae25000000002281
noncomputable def c2145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4804581e4c18000162930616b858a4c19bae1628000004538283e002d77840f85775de183e15dd77840006045382
noncomputable def c2145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66572738017) c2145tll c2145tlr
noncomputable def c2145trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7eebbac24c1e0016b0800796bbac24c1e5aeeb08007eeb882e4c1e00020b800796b882e4c1e5ae20b9307eeb882e
noncomputable def c2145trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x570b7db026002d70fc0005775c3f02615dd70fc098000b7b3002c5ae172800b6eb85ca0000229d20c098570b7b3
noncomputable def c2145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307799435970) c2145trl c2145trr
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1308907550) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdd765aef75c16b8aeea02d70228045000b5c080010000), (unpackWindows 5 3 5 0x1304c1e003c0048000), c2145t⟩
theorem c2145tll_closed : every (GhostNGram.checkLocal c2145M c2145S 2) c2145tll.values = true := by
  decide +kernel
theorem c2145tlr_closed : every (GhostNGram.checkLocal c2145M c2145S 2) c2145tlr.values = true := by
  decide +kernel
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 2) c2145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66572738017) c2145tll c2145tlr (by decide +kernel) c2145tll_closed c2145tlr_closed
theorem c2145trl_closed : every (GhostNGram.checkLocal c2145M c2145S 2) c2145trl.values = true := by
  decide +kernel
theorem c2145trr_closed : every (GhostNGram.checkLocal c2145M c2145S 2) c2145trr.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 2) c2145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307799435970) c2145trl c2145trr (by decide +kernel) c2145trl_closed c2145trr_closed
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 2) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1308907550) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 21321471207
noncomputable def c2146tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x17dd30965c95f7463d026400098540005f62281972400018540995f6261594640000a04004befba488cb8fbee92000496fba48000000004000003efb1008cb85bee9200000002281
noncomputable def c2146tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x120116478004ec4591e4c98fbed629326000058a4c985bed62b928800091e00000114e0a5195f747f1e4980000e0a51951f7e6d946402df9b411951f7e6d04657dd1fc40006c45382
noncomputable def c2146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75431116397) c2146tll c2146tlr
noncomputable def c2146trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x305bed74b9263efb5d2e4a3ba3ef28008ee8fbca4ca3ba3ef2b92616fb5d24ca20016f29328befb92ee4a2fbee4bb92896fb92e00225bee4b932896fb92e0022fbee4bb9288005bca
noncomputable def c2146trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x25c951f7dc700017dae38c00051f7dc7026402df71e5c900b7dc7026547df71c099000b8b302657dae2cc00008a74838cb8001657a32e6e8f95e9724001e2ce5c95f6b8b3
noncomputable def c2146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3287266770) c2146trl c2146trr
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316541696302) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7df65bee8fb80b7bee9ba3f6228045000b7d880010000), (unpackWindows 10 3 5 0x232e4b92946408c809972514ca200440048000), c2146t⟩
theorem c2146tll_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tll.values = true := by
  decide +kernel
theorem c2146tlr_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tlr.values = true := by
  decide +kernel
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75431116397) c2146tll c2146tlr (by decide +kernel) c2146tll_closed c2146tlr_closed
theorem c2146trl_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146trl.values = true := by
  decide +kernel
theorem c2146trr_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146trr.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3287266770) c2146trl c2146trr (by decide +kernel) c2146trl_closed c2146trr_closed
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316541696302) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
