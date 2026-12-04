import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c1981M : Machine 4 := unpackMachine4 1324477537
noncomputable def c1981tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a6977ddf3169a5df77cc2a6877ddf3169a1df77cc001977ddf30a9a00077cc5a68001df300003eefbb00000000060000000efbb00018001df300061df77cc
noncomputable def c1981tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb77de694a95ddf79a5000a77de694a959df79a55a5677de6940001df7281000177dca052b4beefbd04ad203bef40054beefbd00000000ca0400280079a5
noncomputable def c1981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683778000) c1981tll c1981tlr
noncomputable def c1981trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ad277dd6f8054ddf75be0152001d6f92b480075be015277dd6f8002800048e2a56000227805480003822a56001e71569580079c54ae20000e09695800089e
noncomputable def c1981trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x152fbce8bd2b4bef3a2f0000fbcd85c05480f3a2f4ad203ce8bca95beef4de5a56fbbd37969580ef4de000a03bd378a9580ef4de000afbbd37800000f3617
noncomputable def c1981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1285501711806) c1981trl c1981trr
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1552058120613) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2efb9df77dde03bc0038000), (unpackWindows 6 3 5 0x1695952b4ad202a40028000), c1981t⟩
theorem c1981tll_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tll.values = true := by
  decide +kernel
theorem c1981tlr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tlr.values = true := by
  decide +kernel
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683778000) c1981tll c1981tlr (by decide +kernel) c1981tll_closed c1981tlr_closed
theorem c1981trl_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981trl.values = true := by
  decide +kernel
theorem c1981trr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981trr.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1285501711806) c1981trl c1981trr (by decide +kernel) c1981trl_closed c1981trr_closed
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1552058120613) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 1324477557
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4ff1ffc40f100c00fcc3f03f1
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ccfef0c8c3ef0fbcfe
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 1324477577
noncomputable def c1983tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040001df7281001977ddf30b1a5df77cc5c6977ddf300061df77cc2c6877ddf30b1a00077cc0000000060000600077cc5c68001df3171a1df77cc
noncomputable def c1983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ae20000e08002800048e2c5777de715715ddf79c501520000e08b159df79c55c5677de71571580079c5000a001e694b1580079c5000a77de714002ddf79c5
noncomputable def c1983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98529921) c1983tll c1983tlr
noncomputable def c1983trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ae203bef48058beefbd2016377dd6fa2b8ddf75be016203bef4a2b880075be016277dd6f80003eefbb25c56000227800000efbb20162001d6fa2b89df75be
noncomputable def c1983trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x162fbce8be2b8bef3a2f0000fbcd85c05880f3a2f8ae203ce8bcb15beef8de5c56fbbe37971580ef8de000a03be378b1580ef8de000afbbe37800000f3617
noncomputable def c1983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386054544338) c1983trl c1983trr
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761685608606) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2efb9df77dde03bc0038000), (unpackWindows 6 3 5 0x22b880b15c5658ac0028000), c1983t⟩
theorem c1983tll_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tll.values = true := by
  decide +kernel
theorem c1983tlr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tlr.values = true := by
  decide +kernel
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98529921) c1983tll c1983tlr (by decide +kernel) c1983tll_closed c1983tlr_closed
theorem c1983trl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983trl.values = true := by
  decide +kernel
theorem c1983trr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983trr.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386054544338) c1983trl c1983trr (by decide +kernel) c1983trl_closed c1983trr_closed
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761685608606) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 2988477217
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf83c3ffcbf32f3c8c3e3ff4cfd0ff40f100c033003f7c32
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 3884477217
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf30f80fe33f403003c7c32
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 5228477217
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033fc3200c00f133f4c3e
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 5548477217
noncomputable def c1987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033fc3200c00f133f4c3e
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  decide +kernel
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 6188477217
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c323fc7ff133f70f10fc70f000c00f003c73f1
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf00cc00ff0f8cfef3f80cf
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 7724477217
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83cff3cbff230f8ffdf0c80f100c033033f7f32
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 9388477217
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83fd3ff40f100c03300cc4cfd
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0f0fff233cbcf23fc8c3e
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 10028477217
noncomputable def c1991tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf40f100c03f00cc43f1
noncomputable def c1991tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbffdf3f43fd3ff7c32
noncomputable def c1991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1991tll c1991tlr
noncomputable def c1991trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8cfef3f8f3effc8c3ef0fbf3e
noncomputable def c1991trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf03cc3f3033fccf
noncomputable def c1991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1991trl c1991trr
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1991t⟩
theorem c1991tll_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tll.values = true := by
  decide +kernel
theorem c1991tlr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tlr.values = true := by
  decide +kernel
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1991tll c1991tlr (by decide +kernel) c1991tll_closed c1991tlr_closed
theorem c1991trl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991trl.values = true := by
  decide +kernel
theorem c1991trr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991trr.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1991trl c1991trr (by decide +kernel) c1991trl_closed c1991trr_closed
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 10284477217
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83cff3cbff230fbc320cc8cfd00c00f13ff7f32
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 11628477217
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fbff230fbf32fff7c32f3cbcfd0fc4cfd0fc00300cc00f003c4ffd
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cf0ff03c30ffc3c00f000c3033ffbf3e33fbcfefff8c0f
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 11948477217
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3cfffc8c3e3cfbc32fcc8cfd00c00f13ff7cf2
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 12588477217
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30fbc3ef3cbc32fccbff23ff4cfdf3f40f100c00f00fc7ffd
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0330cccffe33fbcfefff8c0f
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 14124477237
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffc3230f83ff03c70f100c300c3330cfd
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 14124477337
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83ffffcbf32f3c8c3e3ff40f133f4ccc00c030c3f33c32
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 14124477437
noncomputable def c1998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3ef3f7c320fffcfc03c7c3c00c3c3033f0cfd
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1998t⟩
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  decide +kernel
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 14124477457
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0c8c3ef3fccfd03c7c3df3f0030f0f0cfcf0c7cfd
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 14124477477
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fbc3e0ffccfdf3f7cfc00c0cfc03c7c32
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 14124477497
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff0c8c3e0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 14124477537
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef0c8c3ef0f8ffe
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 14124477577
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfdf0c80f100c0cfcf3f0cfd
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe33fbcfe0ffbffe
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 14124477597
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fff0c8c3e03c403033f0cfd
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 15404477217
noncomputable def c2005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f83ff33f403003c7c32
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2005t⟩
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  decide +kernel
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 16684477217
noncomputable def c2006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0fffc3230f8cfd00c00f1f3f7c3e
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2006t⟩
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  decide +kernel
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 18028477217
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f4cf100c303003c7cf1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 18668477217
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 20524477237
noncomputable def c2009tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3496001db79d0961e0001d06c1496001db79d187900000141c0000000000c01e414000003000000076cf0c00961e1db3cb40
noncomputable def c2009tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14961b3cb35e587900000cd512614c00076d7400050001db2560d2476dd621000000000c50100001b3c31405e40d0001db25
noncomputable def c2009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1413542795396) c2009tll c2009tlr
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3498401db753d87900076cf371498401db753cd2610001d36e60d2401db84f852610001d36e0000001db3c5c960d1db3c92e0001476cf243898530000171e000140000243801490000070240d2400001c0a14d700000702790340000243801490076e13e
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 231277226806649) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 6 0x76c76cf0001c0000), (unpackWindows 13 3 6 0xd26114984961e3496052582614d879025835e40d60d240149000140000), c2009t⟩
theorem c2009tll_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009tll.values = true := by
  decide +kernel
theorem c2009tlr_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009tlr.values = true := by
  decide +kernel
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1413542795396) c2009tll c2009tlr (by decide +kernel) c2009tll_closed c2009tlr_closed
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 231277226806649) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 20524477277
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbb5e0000e08002800048e85da001e6f400280079a54dda001e6f405480003820000000ca053081e7585c842079d61700549e7585c000000006000001e6b1802a6079d61700004d63281
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x130b80f3ab7842e03ceadc00000f35974c2003cef5a10800f3bd62a6e03ceadd30b80076ce842e001db3805480f3bae4dda0001e7a176800079e2a6e001db38a9800f3bd6
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702985358) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679ac0038000), (unpackWindows 11 3 5 0x1085d30b953784209840a9842ed4dda02a40028000), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 2) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 2) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 2) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702985358) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 20524477297
noncomputable def c2011tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x152bade5932f4aebb5c801527ade5932f49eb796401527aed7232f49ebb5c8000000006000001ead1800000bab4600054aebb5c8
noncomputable def c2011tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa7ab52380548000382cbe20000e08002800048e000b5daea95397d76baa50000000ca0400055a3281000a001ea953978007ac5
noncomputable def c2011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501655292260) c2011tll c2011tlr
noncomputable def c2011trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcbd203d73b9e9c80077d62a735dadf59e9cd76b7d6015203d72d8054ed75cb64e5e00022793979ebb4ae4e5ebaed2b8a9c80077d6
noncomputable def c2011trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a65b5d777ca9900f5ddf7a6403d777ca996d75ddf7a7203d6efca9ced75bbf000003d5a5c0006d756972a7203d6efde9ced75bbf
noncomputable def c2011tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501721083118) c2011trl c2011trr
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 720032910) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2ebb3d77b5d407aaead3d5b5dac0038000), (unpackWindows 7 3 5 0xf4e4a9ca72fcbd202a40028000), c2011t⟩
theorem c2011tll_closed : every (GhostNGram.checkLocal c2011M c2011S 2) c2011tll.values = true := by
  decide +kernel
theorem c2011tlr_closed : every (GhostNGram.checkLocal c2011M c2011S 2) c2011tlr.values = true := by
  decide +kernel
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 2) c2011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501655292260) c2011tll c2011tlr (by decide +kernel) c2011tll_closed c2011tlr_closed
theorem c2011trl_closed : every (GhostNGram.checkLocal c2011M c2011S 2) c2011trl.values = true := by
  decide +kernel
theorem c2011trr_closed : every (GhostNGram.checkLocal c2011M c2011S 2) c2011trr.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 2) c2011tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501721083118) c2011trl c2011trr (by decide +kernel) c2011trl_closed c2011trr_closed
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 2) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 720032910) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 20524477337
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f43f133f7fcc0f30fcc03c4f0cf03030c00300300cc03f03033f0c
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcffe33fbcfefff8f3e30fbc3ef3cbffdf0cbf32ffcbf3e
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 20524477377
noncomputable def c2013tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28007aa54ede001eb176f8aeb996c0000000ca0400055a328101527ae65b36f89eb996c000000006000001ead1800000bab4600054aeb996c
noncomputable def c2013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23b7800089e000b5ccae980029ead48e000abab52393b7800089e01520000e0b6f88000382000b5caeb753b7d72badd8edf5caeb74002800048e
noncomputable def c2013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454439623365) c2013tll c2013tlr
noncomputable def c2013trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5baeb95cadbeebae572a3b7d732bc6016e7ae572b6fb9eb95ca015203d76d8054e575db68ede7ae62b93b7aeb98ae8edebae62b93b7d732bc6
noncomputable def c2013trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9de575cbf7c7795d72fc00065756972a7603d72fdf1d80f5cbfdbe203d779b6f8e575de67c76001df58a9dd72b7d67c775cadf5800000f5697
noncomputable def c2013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729473382358) c2013trl c2013trr
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1354960181422) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2eb93d7395d407aaead3d5b5cac0038000), (unpackWindows 8 3 5 0x7c7654ef6f8c76f4ede02a40028000), c2013t⟩
theorem c2013tll_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tll.values = true := by
  decide +kernel
theorem c2013tlr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tlr.values = true := by
  decide +kernel
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454439623365) c2013tll c2013tlr (by decide +kernel) c2013tll_closed c2013tlr_closed
theorem c2013trl_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013trl.values = true := by
  decide +kernel
theorem c2013trr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013trr.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729473382358) c2013trl c2013trr (by decide +kernel) c2013trl_closed c2013trr_closed
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1354960181422) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 20524477437
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfef3f7c3230fbcfe
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 20524477457
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff43f133f7cfd3ff3ffc00c03f00ff00f1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef0c8c3ef0f8ffe
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 20524477477
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f4ffc00c03f00ff3ffc
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3fffcfe30fbc3e33f8ffe
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 20524477497
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83f133f7cfd3ff3ffc00c03f00ff00f1
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffef0f8cfef3f8cff
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 20524477537
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f4ffc00c03f00ff3ffc
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3fffcfe30fbc3e33f8ffe
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 20524477557
noncomputable def c2019tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa001ea972f5ceb79e40000000ca0400055a328101527ade7932f59eb79e4000000006000001ead18000013ab4600054ceb79e4
noncomputable def c2019tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cead48ecbe20000e08002800048e000a7ab52397978007ac54e5f5bceab5797d6f3aad4e5e001eb140548000382
noncomputable def c2019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762264229) c2019tll c2019tlr
noncomputable def c2019trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ebc80077d64e5f3add739797ceb75ce2a72001df593979eb75ce5e5e000227805480f5cb6015379d72d97979eb75ce
noncomputable def c2019trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ebcde75bbf2a7203d6efdebc80f5bbf2a7379d6efc00000f56977af35bcdf5b2f580f5cdecbd779d73780005e75697
noncomputable def c2019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729296091094) c2019trl c2019trr
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1346338031774) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4eb73d6f79d407ad6f39d5a7ab40038000), (unpackWindows 8 3 5 0x7af254e5797a72fcbd602a40028000), c2019t⟩
theorem c2019tll_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tll.values = true := by
  decide +kernel
theorem c2019tlr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tlr.values = true := by
  decide +kernel
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762264229) c2019tll c2019tlr (by decide +kernel) c2019tll_closed c2019tlr_closed
theorem c2019trl_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019trl.values = true := by
  decide +kernel
theorem c2019trr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019trr.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729296091094) c2019trl c2019trr (by decide +kernel) c2019trl_closed c2019trr_closed
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1346338031774) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 20524477577
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83f133f7cfd3ff3ffc00c03f00ff00f1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe30fbc3e33f8ffe
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 21804477217
noncomputable def c2021tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb569e338d52d5a001e2f5b5680078bd000a78ce3540004e2b281000000006000000003281000078aca0400280078a5
noncomputable def c2021tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d5a0001e78002800048e2d5a0001e780548000382000b38ce354b56ce338d56d5b38ce356ad78000382
noncomputable def c2021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878677207253) c2021tll c2021tlr
noncomputable def c2021trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d5a03c6b3805ace336c6ab6b38cdb1805a9e336c6000b19c6ab805a80076c6ab6a001db1aada9e336c6
noncomputable def c2021trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab6b19c66deada80f19b7016b19c66dc00046715972d5b19c6b39b56c671ace000003c565c05a80f19b7
noncomputable def c2021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878646528718) c2021trl c2021trr
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672078510) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x27199e338ce203c40038000), (unpackWindows 6 3 5 0x2ada80b56d5a5ab40028000), c2021t⟩
theorem c2021tll_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tll.values = true := by
  decide +kernel
theorem c2021tlr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tlr.values = true := by
  decide +kernel
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878677207253) c2021tll c2021tlr (by decide +kernel) c2021tll_closed c2021tlr_closed
theorem c2021trl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021trl.values = true := by
  decide +kernel
theorem c2021trr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021trr.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878646528718) c2021trl c2021trr (by decide +kernel) c2021trl_closed c2021trr_closed
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672078510) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 23084477217
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbc320fc8cfd00c00f10fc7cfd
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe33fbcfe0ffbffe
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 24748477217
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffcc3ef3cbff23cf8ffdf0c80f100c033033f7f32
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 25388477217
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfdf0c83f100c03f003c4cfd
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffe33fbcfe3ff83f3
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 1772645277
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c323cc40f1c3c70cc0cc700c00c000c0333331
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3c0c3c30c03e33cbcf230f80cf
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 2412645277
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cfc4ff1ffc70f100c300c03c43f1
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0f3333fcfe30fbc3e33f80f3
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 1708645297
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3ef0c8c3e000f0f133c700c00c303003c7cf1
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 2348645297
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc700c00c00f0c3c00f1
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c033333ccfef0c8c3ef0fbcfe
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 1708645377
noncomputable def c2029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0cc03c4032c03030c00c0330003330c
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333cc3e3ccbf32f3c8f3e
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2029t⟩
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 1772645377
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc320cc40f100cb30c033300c00c000c0c330cc
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0c3033cccff3c8c3e3ccbf3233c8f3e
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 2348645377
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320fc403230cb00c00c03f000300f1
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf03cc0cf333cffef0f8cfef3fbffe
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 2412645377
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf33f8c3ef0f80f330c83f100cb00c00c000c03c7c32
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 1708645397
noncomputable def c2033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30f8003300c0f100c000cc033c32
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2033t⟩
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  decide +kernel
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 2348645397
noncomputable def c2034tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c00f0c3c330c
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbf32f3cbff103c43f13fc7c32
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2034tll c2034tlr
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333cf33f0cc333f3f8f3efcf8cfe30cff33
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2034t⟩
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tll.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tlr.values = true := by
  decide +kernel
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 1324789437
noncomputable def c2035tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fc30ff030fccc3f003fc300f3c03c000c33030fc0c0f03c
noncomputable def c2035tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc8f032fc0c833f2f03f4f0fd003c700f1303f7f0fd
noncomputable def c2035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c2035tll c2035tlr
noncomputable def c2035trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f33fe3cffbf3fe3c3fbf0fefcfc8303efc0f833fe
noncomputable def c2035trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3c33ff0cf03f3fcfcf
noncomputable def c2035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209103) c2035trl c2035trr
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2035t⟩
theorem c2035tll_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tll.values = true := by
  decide +kernel
theorem c2035tlr_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tlr.values = true := by
  decide +kernel
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c2035tll c2035tlr (by decide +kernel) c2035tll_closed c2035tlr_closed
theorem c2035trl_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035trl.values = true := by
  decide +kernel
theorem c2035trr_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035trr.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209103) c2035trl c2035trr (by decide +kernel) c2035trl_closed c2035trr_closed
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 1708645577
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc83fccff00f1ccf00fc00c0330c0f30fc
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3333c3cfffc8c3ef3c83f23fc8f3e
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 1772645577
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333c3cf30f83f23fc83c3f0c833103c40fc00c303c0ff0cf2
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 2348645577
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc3203c43f133cb0fc0ff303c00c03f003f33fc
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf0fccccf0f3fcfe3ffbc3effc8c3e33fbffe
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 2412645577
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fc8cf20fc7c32f3c83fccff00fc00c303cc3f00f1
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cffefff8cfe30fbc3ef3f83f3
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 1708645597
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3f33fc03c433c00c0330c0f333c
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf330cfc3333cf3ef3cbff230f80c3
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 2348645597
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e0fc7ffc03c7c32cff30fc0ff303c00c03f003f0ffc
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccfffccccf0f3fcf30fcfffef3f8ffe33ccff3
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 2988669217
noncomputable def c2042tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc340cdc037cf1003430dc3c7f3003c733000c03303cc0cf1
noncomputable def c2042tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbf320cc8f3203c803230c83cd3337ccdcf37c32
noncomputable def c2042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2042tll c2042tlr
noncomputable def c2042trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83fe03f8f3efcf8cfe0cf8c3ef0f803e3fcbff2c0fb33e
noncomputable def c2042trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3c3033f0c3fff80c30f0f0cf
noncomputable def c2042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2042trl c2042trr
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2042t⟩
theorem c2042tll_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tll.values = true := by
  decide +kernel
theorem c2042tlr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tlr.values = true := by
  decide +kernel
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2042tll c2042tlr (by decide +kernel) c2042tll_closed c2042tlr_closed
theorem c2042trl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042trl.values = true := by
  decide +kernel
theorem c2042trr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042trr.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2042trl c2042trr (by decide +kernel) c2042trl_closed c2042trr_closed
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 3628669217
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff373cd3f3700d3fc7ff10f343f103c70f13fc00300fc33f0ffc33f1
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc3ccccffffb3fe3ff80f3f3fb0fe33fbc3ef0c8c3e03f83fe
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 2604693217
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf3e333fcf2f0cbf3230f80cdc03730d3cc003030c033003c70cd
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 2988709217
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb30dc334032003700d00c033003c430d
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333cc3e3ccbf32f3c8f3e
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 3628709217
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c03403230c83f100c03f003c400d
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf03cc0cf333cffef0f8cfef3fbffe
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 2604773377
noncomputable def c2047tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4bd2fac77593c7bd2f0477593c000a9ac77593c000a90477593c0000000000180000000476d18000000ac76d1804bd2f0477593c
noncomputable def c2047tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8eda32814bde98eeb1de00000000003281000058eeb1de00000500011de02a5e900011de04bde900011de02a5e98eeb1de0
noncomputable def c2047tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2178337291589948) c2047tlll c2047tllr
noncomputable def c2047tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x4bd2f000003827bd38ac7758ad000a900000382000b8ac7758ad4bd38047758ad7bd38047758ad4bd38ac7758ad7a5efdd63baa57a5ef0023baa50152fdd63baa57bd380000089d00000dd63b695000b80000089d4bd380000089d0152f0023baa5000b8047758ad
noncomputable def c2047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2340501) c2047tll c2047tlr
noncomputable def c2047trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4bde98eeb2bbe000a9dd63b7b62a5e98eeb2bbe000058eeb2ba6000050000048e000050476d48e00005ac76d48e000a90023b7b6
noncomputable def c2047trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7bd37047755ca000b7047755ca4bd37047755ca2a5e9ac7757c64bde9000007c62a5e9047757c64bde9047757c64bde9ac7757c6
noncomputable def c2047trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 745370099386310) c2047trll c2047trlr
noncomputable def c2047trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x4bde98eeabc5f000058eeabc5f2a5e98eeabc5f2a5e900007c3f7a5ef8eeb14ee0000500007c274bde900007c3f7a5ef000114ee7bd2fdd63b7d60152f000114ee7bd2f0023b7d64bd37ac7755ca7bd37ac7755ca4bd2f0023b7d64bd2fdd63b7d60152f8eeb14ee
noncomputable def c2047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 788872517066) c2047trl c2047trr
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2178334398088066) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0xdd63b0023bac775047758eeb100011ac76d0476d00000), (unpackWindows 9 4 5 0x7a5ef7bd2f4bd2f0152f4bde92a5e9000a90000500000), c2047t⟩
theorem c2047tlll_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047tlll.values = true := by
  decide +kernel
theorem c2047tllr_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047tllr.values = true := by
  decide +kernel
theorem c2047tll_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2178337291589948) c2047tlll c2047tllr (by decide +kernel) c2047tlll_closed c2047tllr_closed
theorem c2047tlr_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047tlr.values = true := by
  decide +kernel
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2340501) c2047tll c2047tlr (by decide +kernel) c2047tll_closed c2047tlr_closed
theorem c2047trll_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047trll.values = true := by
  decide +kernel
theorem c2047trlr_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047trlr.values = true := by
  decide +kernel
theorem c2047trl_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 745370099386310) c2047trll c2047trlr (by decide +kernel) c2047trll_closed c2047trlr_closed
theorem c2047trr_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047trr.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 788872517066) c2047trl c2047trr (by decide +kernel) c2047trl_closed c2047trr_closed
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 3) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2178334398088066) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 2604773397
noncomputable def c2048tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca040028013de04c52004f7817148013de073973dde9130e5cf77a44000000006000004f6d18001533dde910b85cf77a44
noncomputable def c2048tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1713ddd745ce74f775d1c39d3ddd744b874f775d12a6209eee95cb8827bba5000009eda5405c000099d8a7000026770b8827bba5
noncomputable def c2048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114963073) c2048tll c2048tlr
noncomputable def c2048trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a62004d3b9ce5827b8dec39609ee378b85827b8de015209ee2d931480008ce8a620000e08002800048e000b3db523971480008ce
noncomputable def c2048trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17148007c472e1dbbd1cbc05c6ef472f4c52001f11dce76ef472fc2e2004d3b80028007c27000bbbd309f0e76ef472f
noncomputable def c2048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973671769326) c2048trl c2048trr
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x27b9eee004e7b68000), (unpackWindows 15 3 5 0x2e30b8b9712a625c3b0e739ce2e17872dce5ae294c5202a40028000), c2048t⟩
theorem c2048tll_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tll.values = true := by
  decide +kernel
theorem c2048tlr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tlr.values = true := by
  decide +kernel
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114963073) c2048tll c2048tlr (by decide +kernel) c2048tll_closed c2048tlr_closed
theorem c2048trl_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048trl.values = true := by
  decide +kernel
theorem c2048trr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048trr.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973671769326) c2048trl c2048trr (by decide +kernel) c2048trl_closed c2048trr_closed
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 2604773577
noncomputable def c2049tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000a00477812f48011de05bd20047780b75c7759bc00000000600000476d18001531dd66f2f75c7759bc
noncomputable def c2049tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000123805480003827a5e0000e08a97823baa5000008eda5405c000089d7a700002276eb7823baa5
noncomputable def c2049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114963073) c2049tll c2049tlr
noncomputable def c2049trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16f1dd57392f480007c65bd20001f1af7beeb3bae000bbacee9805beeb3bae2defbaceeb8054823b7b6
noncomputable def c2049trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5bd2001f0fc0028007c274bd2001f0fca9780114eebdef1dd5738b75823b7d6bdd608edf5aeb780114ee
noncomputable def c2049tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789140952526) c2049trl c2049trr
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745985166) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x23b8eea00463b68000), (unpackWindows 12 3 5 0xbdee5bdc05bdd6f2a5f7bacb75ade94bd202a40028000), c2049t⟩
theorem c2049tll_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tll.values = true := by
  decide +kernel
theorem c2049tlr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tlr.values = true := by
  decide +kernel
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114963073) c2049tll c2049tlr (by decide +kernel) c2049tll_closed c2049tlr_closed
theorem c2049trl_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049trl.values = true := by
  decide +kernel
theorem c2049trr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049trr.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789140952526) c2049trl c2049trr (by decide +kernel) c2049trl_closed c2049trr_closed
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745985166) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 2604773597
noncomputable def c2050tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4bd2f047359bc7bd2faaf359bc000a9047359bc000a9aaf359bc000000000018000000aaf2d180000000472d1804bd2faaf359bc
noncomputable def c2050tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2a5e900011cd84bde98e6abcd80000500011cd8000058e6abcd8000055e6abcd82a5e95e6abcd84bde95e6abcd82a5e98e6abcd8
noncomputable def c2050tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2178334472755644) c2050tlll c2050tllr
noncomputable def c2050tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xb6047355cd4bd36aaf355cd7bd36aaf355cd7a5ef00239aa57a5efcd579aa50152f00239aa5000b6aaf355cd7bd360000089d000b60000089d4bd360000089d00000cd5796950000000003281000005e5a3281000008e5a328100000002396950152fcd579aa5
noncomputable def c2050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1334708331945176) c2050tll c2050tlr
noncomputable def c2050trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2a5e9aaf357ae00005aaf2d48e000050472d48e7bd2f000003827bd36047355cd000a9000003824bd2f00000382000050000048e
noncomputable def c2050trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7bd2fcd5797d64bde9000007c64bd2fcd5797d6000a9002397b62a5e9047357ae4bde9047357ae000a9cd5797b62a5e9000007c6
noncomputable def c2050trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1334711199946670) c2050trll c2050trlr
noncomputable def c2050trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x4bde98e6b3b3f4bde95e6b3b3f2a5e98e6b3b3f4bde900007b3f000058e6b3b272a5e900007b3f2a5e95e6b3b3f0000500007b270152f000114e67a5ef000114e60152f8e6ab4e67bd2f002397d60152f5e6ab4e67a5ef5e6ab4e67a5ef8e6ab4e6000055e6b3b27
noncomputable def c2050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1333909470287830) c2050trl c2050trr
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1333939607393741) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x239cd57904735aaf35000110472daaf2d8e6ab5e6ab00000), (unpackWindows 9 4 5 0x7a5ef7bd2f4bd2f0152f4bde92a5e9000a90000500000), c2050t⟩
theorem c2050tlll_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050tlll.values = true := by
  decide +kernel
theorem c2050tllr_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050tllr.values = true := by
  decide +kernel
theorem c2050tll_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2178334472755644) c2050tlll c2050tllr (by decide +kernel) c2050tlll_closed c2050tllr_closed
theorem c2050tlr_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050tlr.values = true := by
  decide +kernel
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1334708331945176) c2050tll c2050tlr (by decide +kernel) c2050tll_closed c2050tlr_closed
theorem c2050trll_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050trll.values = true := by
  decide +kernel
theorem c2050trlr_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050trlr.values = true := by
  decide +kernel
theorem c2050trl_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1334711199946670) c2050trll c2050trlr (by decide +kernel) c2050trll_closed c2050trlr_closed
theorem c2050trr_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050trr.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1333909470287830) c2050trl c2050trr (by decide +kernel) c2050trl_closed c2050trr_closed
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 3) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1333939607393741) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 2988789217
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fccb0fd0ff73fdc0f733d00c033003c40fd
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3333c3cfffc8c3ef3c83f23fc8f3e
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 3628789217
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc320ff73fd33cb03d03f40f100c03f00fc70fd
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf0fccccf0f3fcfe3ffbc3effc8c3e33fbffe
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 5548645217
noncomputable def c2053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c00330fbc3ec03ccf1f3c40f100c3030c3c7c32
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2053t⟩
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  decide +kernel
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 5868693217
noncomputable def c2054tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1f0cc000f1c03c70330000c0303000cc0c330
noncomputable def c2054tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032ff3c400cdc03373cf1333c7ccf10f3c4fcf1
noncomputable def c2054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c2054tll c2054tlr
noncomputable def c2054trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ffccf80033c00cf333efc3c8303e0ccf8f33e
noncomputable def c2054trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c2054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c2054trl c2054trr
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2054t⟩
theorem c2054tll_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tll.values = true := by
  decide +kernel
theorem c2054tlr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlr.values = true := by
  decide +kernel
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c2054tll c2054tlr (by decide +kernel) c2054tll_closed c2054tlr_closed
theorem c2054trl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trl.values = true := by
  decide +kernel
theorem c2054trr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trr.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c2054trl c2054trr (by decide +kernel) c2054trl_closed c2054trr_closed
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 5868701217
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cb0f103370cdccc4f3100c0c300cc40f1
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cfc03c0cf30f8033003f0cf
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 5868773217
noncomputable def c2056tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c7c3f0003c703f0000c0303000fc0c3f0
noncomputable def c2056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f4fff1fffc43ff1c3fc4cff1f3fc73ff1
noncomputable def c2056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2056tll c2056tlr
noncomputable def c2056trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccffbf0fe0cffbf03e3c0cbf0320c0f8f0fe
noncomputable def c2056trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33f30cf3c33fc00ffcffb00333003c30cf
noncomputable def c2056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c2056trl c2056trr
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2056t⟩
theorem c2056tll_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tll.values = true := by
  decide +kernel
theorem c2056tlr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tlr.values = true := by
  decide +kernel
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2056tll c2056tlr (by decide +kernel) c2056tll_closed c2056tlr_closed
theorem c2056trl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trl.values = true := by
  decide +kernel
theorem c2056trr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trr.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c2056trl c2056trr (by decide +kernel) c2056trl_closed c2056trr_closed
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 5868781217
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333ccfef0c8c3ef0fbcfe
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 6188645217
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00f0c3c30f1
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fcfe30fbc3e33f8033
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 7724645237
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7f0c03c430c00c00f0c3c0f0c
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333fc3effc7c3230f8cfe
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 7724645257
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8ccf03c40300c33c32
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 7788645277
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032003c800f1033c4303203c3000cc000c0033000c3003cc
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c0fc30033c30cf0ccf800fe00fc8003e0c0f803c3
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 7916645277
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30f80fe0f0fc3200c030c03c40f2
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 7980645277
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3203c80f100c03300c33c32
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c3c3ffc8c3e3cf80cf
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 8108645277
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf30f83f2ffc8f3e03cbc32fcc830c00c033003c7cf2
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 8172645277
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0cbf3203c833100c03300c300f1
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f0cccf0f3cc3e0fc8ff2ffc8f3e
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 8236645277
noncomputable def c2066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333cf3effc8c3e030fcf2fcc80f2f0c80300c300f10cc83f2
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2066t⟩
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  decide +kernel
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 8300645277
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333c00330f8f3e0c0c3f203cbcf2f0c80300c300f1fccbff2
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 8556645277
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbc3203cbf0c00c030c3c300f1
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333c3f3f0f8cfef3f8ff3
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 8620645277
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc3e0fcfc3200c030c03c40f2
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
