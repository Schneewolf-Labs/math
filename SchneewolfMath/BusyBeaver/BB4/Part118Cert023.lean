import SchneewolfMath.BusyBeaver.BB4Partition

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
