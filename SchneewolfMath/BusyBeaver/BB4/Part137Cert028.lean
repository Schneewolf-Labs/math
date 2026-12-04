import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1922M : Machine 4 := unpackMachine4 20517355237
noncomputable def c1922tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7cd71d66cf1f3580034447cd63d66cf1f3e80038b000003d66cf00004759b3c7cd60001031f3580001809ad000010326b400001800000000060168400001803cd600006000000f59b1c
noncomputable def c1922tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5be6000f4b40f98071d7501e6000f4b66b400036217cd6000d8840f98003d2d5dbc01c6ba176f0003ae805bc01c6ba26bb0e3af649aec01ebd9000b0e3af6405bc000eba00000003201
noncomputable def c1922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953293668) c1922tll c1922tlr
noncomputable def c1922trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e01d66ca6b780759b25be601b3ab9f35806c7a203e601b3aba6b780039b25be60001638000006438201e6000163800b0e35679002c01d59e66bb00756799aec38d59e40038003992
noncomputable def c1922trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e38eb33e6b78e3accf001e01eb33df35c6ac7da000e01eb33e6b7807accf7cd63ab1f696f980715d600003ab1f696f980035d69ade38d66c80f980035d603e601c575800046ac7da
noncomputable def c1922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028165554) c1922trl c1922trr
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578803600757) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x38e803d0e3500ea01c40018000), (unpackWindows 11 3 5 0x135d800b2df303e603ce6b7800f7cd735a00038000), c1922t⟩
theorem c1922tll_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tll.values = true := by
  decide +kernel
theorem c1922tlr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tlr.values = true := by
  decide +kernel
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953293668) c1922tll c1922tlr (by decide +kernel) c1922tll_closed c1922tlr_closed
theorem c1922trl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922trl.values = true := by
  decide +kernel
theorem c1922trr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922trr.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028165554) c1922trl c1922trr (by decide +kernel) c1922trl_closed c1922trr_closed
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578803600757) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 20517355337
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3300cc3330f0cf03030cfc3000cf3c3ff0fcc0030f0c033003c0c0c
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfef0fbf3efff8cf2ff34332f3340c10f04ccd3f34ff2
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 20517355377
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cdfffc00ccc00307fcf0000c3f030fc3c3f3f0
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3ccf8ff3e0ccfc3cf23ff3403320c3c8f03e
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 20517355437
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc1f3f3ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ffffbf3ef3f833f3fc833233c8fcd3337ccdff37c3e
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 20517355457
noncomputable def c1926tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1926tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d0f07fc130340c1fff3c01fc07cc1
noncomputable def c1926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1926tll c1926tlr
noncomputable def c1926trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc8c3e3f37fcdfc34ccdf334332
noncomputable def c1926trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ffcfbcfefff8c3f
noncomputable def c1926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1926trl c1926trr
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1926t⟩
theorem c1926tll_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tll.values = true := by
  decide +kernel
theorem c1926tlr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tlr.values = true := by
  decide +kernel
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1926tll c1926tlr (by decide +kernel) c1926tll_closed c1926tlr_closed
theorem c1926trl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926trl.values = true := by
  decide +kernel
theorem c1926trr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926trr.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1926trl c1926trr (by decide +kernel) c1926trl_closed c1926trr_closed
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 20517355477
noncomputable def c1927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ff0f0f00f000c3c30fcc3cf0
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340c133f3cfcfff03c1
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1927tll c1927tlr
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe3cfbf3efff8c3e3fcbff233cbc320ccbf32f3cbc3e
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1927t⟩
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tll.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tlr.values = true := by
  decide +kernel
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 20517355497
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00cc830f23c0f800c1000c3f030033f0f0cd
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 20517355537
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0ff0ffc33f3f3c03f3cfcffc3cf00fc3f3000c3c3003c3c3c
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3fbc3efcfbffe33cbfcd0ccbccd0f04ccd3f34ff2
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 20517355557
noncomputable def c1930tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf3fff0fc0f3fcf0000c3f030fc3c3f3f0
noncomputable def c1930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400c100f07f3fcfc3f00cfcff3f3fffc
noncomputable def c1930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c1930tll c1930tlr
noncomputable def c1930trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc83cf20cfc80f323cf34ffcd00cc830f2
noncomputable def c1930trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcfffe0ccfcfcfe3ccf8ff3e3c3f8f3fe
noncomputable def c1930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1930trl c1930trr
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1930t⟩
theorem c1930tll_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tll.values = true := by
  decide +kernel
theorem c1930tlr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tlr.values = true := by
  decide +kernel
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c1930tll c1930tlr (by decide +kernel) c1930tll_closed c1930tlr_closed
theorem c1930trl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trl.values = true := by
  decide +kernel
theorem c1930trr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trr.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1930trl c1930trr (by decide +kernel) c1930trl_closed c1930trr_closed
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 20517355577
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33340c10f04ffc33f3cfcfff3f3cffc3c3c03c0030f0c3f30f3c00fc
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffef3f83fefffbf3e3fcbc3e33c8fcdff343320fc8cfe
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 21925355217
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400c103304f0cdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcff3e00c0c333f0f3c8f03e3ff3403320c3c8f33e
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 21989355217
noncomputable def c1933tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03f3c3fcf03cfc0f0f0000c0f030fc0c3f0f0
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf340ccd0cf3430cdfffc000c103304f0cd
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f83cf20c0f830f23ff340332003c80cf2
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc03033ccf83f3e3fcf8033f
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1933t⟩
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 22053355217
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcd00cc80ccd03304f0cd3cf37f3f0fffc3f0f0000c3f030ff3c000c1
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f000fc033f0ccfc03030030cf33e0f3c8f03e3fcf80cc3
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 22181355217
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd03337fff0ff3c3f3f000307f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f3ccf8ff3e00c0c3cf23c0f803323cf34ffcd0c3c8fc3e
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 22245355217
noncomputable def c1936tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x331dd5ef7d8cc772abdf6331d806f7d8cc7637bdf6331dbdef7d8cc763b55f2331dbed57c800000000600ed58000180cc775955f2331d80037d8
noncomputable def c1936tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b98d5efb6d6e632abedb5b98806fb6d6e6237bedb5b98bdefb6d00003b564740768003b2d0000000c804000564820100015956474076bed5965
noncomputable def c1936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3512707250136) c1936tll c1936tlr
noncomputable def c1936trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xedcbed58ca6e632acb758076dab2ca23b735956328edc8ed58ca000e000da48003d64869200000190e08000490438201da0001638076cab2ca2
noncomputable def c1936trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xedcbdf6ac73b7357dab1c003dab2ab7000e01daadcedc8df6ac76e6357db7580004ab24036e6201db759b988df6dd66e62f7db7580005ab2403
noncomputable def c1936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1896457383382) c1936trl c1936trr
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1896457370477) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2afb3df61bec01d9f6a8ed5acab6aca5595aaf955f57bdef78def00df59200018000), (unpackWindows 5 3 5 0x1db96e6203b40038000), c1936t⟩
theorem c1936tll_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tll.values = true := by
  decide +kernel
theorem c1936tlr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tlr.values = true := by
  decide +kernel
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3512707250136) c1936tll c1936tlr (by decide +kernel) c1936tll_closed c1936tlr_closed
theorem c1936trl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936trl.values = true := by
  decide +kernel
theorem c1936trr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936trr.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1896457383382) c1936trl c1936trr (by decide +kernel) c1936trl_closed c1936trr_closed
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1896457370477) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 22309355217
noncomputable def c1937tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcc776abdf6331d8def7d8cc76f7bdf6331dd5ef7d83b76fb55f2331d80037d800000000600ed580001803b763b55f2331d806f7d8
noncomputable def c1937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf98d5efb6d3e6201bedb4f988defb6d3e62f7bedb40768003b2d000159548040000ed591d0000fb56474003bed5965
noncomputable def c1937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1937tll c1937tlr
noncomputable def c1937trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db6acb758003dab2ca201f23b5632807cbed58ca01da0001638003800369200000190e080004aa438200015920e08003d655692
noncomputable def c1937trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7cbdf6ac7000e01daadc003d5f6ab701f237dab1c0005ab24033e6237db758f98bdf6dd63e6357db7580005ab2a9f
noncomputable def c1937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071729044950) c1937trl c1937trr
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31904693101) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x157d9efb0df600ecfb5476ad655b5656abeaf7bdef1bde01bc0018000), (unpackWindows 5 3 5 0xf93e6203b40038000), c1937t⟩
theorem c1937tll_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tll.values = true := by
  decide +kernel
theorem c1937tlr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tlr.values = true := by
  decide +kernel
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1937tll c1937tlr (by decide +kernel) c1937tll_closed c1937tlr_closed
theorem c1937trl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trl.values = true := by
  decide +kernel
theorem c1937trr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trr.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071729044950) c1937trl c1937trr (by decide +kernel) c1937trl_closed c1937trr_closed
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31904693101) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 22373355217
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd3f33400c1fcfc3fff03c337ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0fcfc0c033fcf8000300c0cf03e3f0f830f23ff3403320f3c8f33e
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 22501355217
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd03337fff0fcfc03ff0003043cf0ff3c030f0000c3f030fc3c033f0
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0fcfc03333ccf8ff3e03ccc30f20f3c8ffcd3cf340fcd00cc8f03e
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 22565355217
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33433c10ff0430c1fffc000c10f307f3f0ff3c033f0fc3c00030fc0c030f00f3c03ff0
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc0f330ccfcff3e3ccf80f3e00cccf03e0c3c83cf23ff3403cd3cf340fcd00cc8033e
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 22629355217
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3400c13c3340ccdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3fcf803330ccfcf03e00cc830f20f3c8f33e
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 22693355217
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34ffcd0333430cd3c3343ccd00307f3f0fffc3f0f0000c3f030ff3c00cc1
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfcf03f00cfcf33f0c3ccff3e00cccf03e0c3c83cf23ccf83cf3
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 22885355217
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400c103304f0cdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcff3e00ccc333f0f3c8f03e3ff3403320c3c8f33e
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 22949355217
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cd3c3340ccd00304fff0fffc00cc13cfc0fcf0ff3c0f0f0000c3f030fc3c3f3f0
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0ccfc0f3f3fcf8f33e0fcf803333c0f80cf20f3c803320ff34ffcd0c3c8333e
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 23013355217
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cd3ff3400c13c3340ccdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc0cf300fcc0ff33ccf8ff3e0c3c83cf23c0f80333
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 23077355257
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33323cccbf0cdf0304f0cd00ccbf30c00304330c000c3f0303cc30c0c1
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f3f3fbfcfe0ccfff03e033fbf0f20c3c8f0f23c0f83cfe
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 23077355277
noncomputable def c1947tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3201003638e3972adf80038e0db7e000e383935800040c00000000600ef58000180e4d6000060000a8078e5c
noncomputable def c1947tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ad00000e0907380003825a0e0000e081b68071c7daf26000f0b77c98003c2d055a01c71f4e738000382
noncomputable def c1947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078052397) c1947tll c1947tlr
noncomputable def c1947trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15e00039e200011c5f7581568078fde06da01e3f780000f17a9e01de000163abc9800058e000e000de4b7c980035c6
noncomputable def c1947trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6f801e2f3c0038078bbf057801e2f3c00a8e38bb700011c5f7b800a8f176f200363c5dbc800d8e38bb7
noncomputable def c1947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119722678754) c1947trl c1947trr
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3800f001c40018000), (unpackWindows 16 3 5 0x6f80af000d8015df275e4c077836d055bc9ae6b42d0741ce739c0038000), c1947t⟩
theorem c1947tll_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tll.values = true := by
  decide +kernel
theorem c1947tlr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tlr.values = true := by
  decide +kernel
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078052397) c1947tll c1947tlr (by decide +kernel) c1947tll_closed c1947tlr_closed
theorem c1947trl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947trl.values = true := by
  decide +kernel
theorem c1947trr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947trr.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119722678754) c1947trl c1947trr (by decide +kernel) c1947trl_closed c1947trr_closed
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 23077355337
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337fccfc33ccc0307c0c0030c0cf3c0030f0c3f30ffc0f0c
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f80fe33fbffe3cf8c3ef0f8cf20cc80f23fcbf3e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 23077355397
noncomputable def c1949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c1949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8fcdff34ccdf333fcc0307ccd
noncomputable def c1949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1949tll c1949tlr
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ffff803ff0fccfefcf80fef0f8cf23fc8c3e3cfbcfe
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1949t⟩
theorem c1949tll_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tll.values = true := by
  decide +kernel
theorem c1949tlr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tlr.values = true := by
  decide +kernel
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1949tll c1949tlr (by decide +kernel) c1949tll_closed c1949tlr_closed
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 23077355437
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f80fe33fbffe3cf8c3ef0f8cf20cc80f23fcbf3e
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 23077355457
noncomputable def c1951tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1951tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdff07c0dfc340c1fff3c01fc07cc1
noncomputable def c1951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1951tll c1951tlr
noncomputable def c1951trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3fc8c3ef0f80f23f37fcd0cc8cf2
noncomputable def c1951trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe03f8cfef3f8c3f
noncomputable def c1951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1951trl c1951trr
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1951t⟩
theorem c1951tll_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tll.values = true := by
  decide +kernel
theorem c1951tlr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tlr.values = true := by
  decide +kernel
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1951tll c1951tlr (by decide +kernel) c1951tll_closed c1951tlr_closed
theorem c1951trl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951trl.values = true := by
  decide +kernel
theorem c1951trr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951trr.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1951trl c1951trr (by decide +kernel) c1951trl_closed c1951trr_closed
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 23077355477
noncomputable def c1952tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1952tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8fcdff34ccdf3f3ffc0307ccd
noncomputable def c1952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1952tll c1952tlr
noncomputable def c1952trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbcf2fcc80f233c8ff2
noncomputable def c1952trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfefcf80fe33fbffe
noncomputable def c1952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1952trl c1952trr
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1952t⟩
theorem c1952tll_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tll.values = true := by
  decide +kernel
theorem c1952tlr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tlr.values = true := by
  decide +kernel
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1952tll c1952tlr (by decide +kernel) c1952tll_closed c1952tlr_closed
theorem c1952trl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952trl.values = true := by
  decide +kernel
theorem c1952trr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952trr.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1952trl c1952trr (by decide +kernel) c1952trl_closed c1952trr_closed
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 23077355537
noncomputable def c1953tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c1953tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fc03f0cfcf3f0ffc
noncomputable def c1953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1953tll c1953tlr
noncomputable def c1953trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33c8ff230f8332f334fcdff340f2
noncomputable def c1953trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfefcf80fe33fbffe
noncomputable def c1953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1953trl c1953trr
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1953t⟩
theorem c1953tll_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tll.values = true := by
  decide +kernel
theorem c1953tlr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tlr.values = true := by
  decide +kernel
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1953tll c1953tlr (by decide +kernel) c1953tll_closed c1953tlr_closed
theorem c1953trl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953trl.values = true := by
  decide +kernel
theorem c1953trr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953trr.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1953trl c1953trr (by decide +kernel) c1953trl_closed c1953trr_closed
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 23077355577
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340c1f3f3ffc3334f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3ff8cfef3fbffefcfbc3e3cf8ff203c8cf230f80fe
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 23077355597
noncomputable def c1955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbfcd0cc80f23337ccd3ff3ffc0304fcd
noncomputable def c1955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1955tll c1955tlr
noncomputable def c1955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8cfef3f83fe3cfbf3e3fc8c3ef0f80fe
noncomputable def c1955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1955trl c1955trr
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1955t⟩
theorem c1955tll_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tll.values = true := by
  decide +kernel
theorem c1955tlr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tlr.values = true := by
  decide +kernel
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1955tll c1955tlr (by decide +kernel) c1955tll_closed c1955tlr_closed
theorem c1955trl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955trl.values = true := by
  decide +kernel
theorem c1955trr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955trr.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1955trl c1955trr (by decide +kernel) c1955trl_closed c1955trr_closed
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 24485355217
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334f3cd0330400cd3c337f3f0fffc3f0f0000c3f030ff3c000c1
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f033fc030300f0c333f3c0f8f33e00cc830f20f3c8ff3e
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 24613355217
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3400c13c334f3cdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc333f0fcfc00ff3ccf8ff3e0c3c83cf23c0f803c3
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 24741355217
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd3cf37fff0003040cc1fc3c3fcf0000c3f03003cc3f3f0
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc03c30ccfc3f3f3c0f8f33e00cc830f20f3c8ff3e
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 24933355217
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34ffcd3c337fff000304fccdff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f033fc03c30300c0f030ccfcf33e3fcf8f03e0c3c83cf23f0f80003
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 25125355217
noncomputable def c1960tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c1960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334f0cd0f3343f0d0c0343c0d0cc3430cd
noncomputable def c1960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1960tll c1960tlr
noncomputable def c1960trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf8fc3e3ccf83cf23ff3403320c3c8f03e
noncomputable def c1960trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc333f0fcfc0c3f033cc03f3000fc033f
noncomputable def c1960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1960trl c1960trr
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1960t⟩
theorem c1960tll_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tll.values = true := by
  decide +kernel
theorem c1960tlr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tlr.values = true := by
  decide +kernel
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1960tll c1960tlr (by decide +kernel) c1960tll_closed c1960tlr_closed
theorem c1960trl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trl.values = true := by
  decide +kernel
theorem c1960trr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trr.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1960trl c1960trr (by decide +kernel) c1960trl_closed c1960trr_closed
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 25253355217
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c8ffcd3c334f3cd00ccbf3f0fffc3f0f0000c3f030ff3c000c1
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff033fc3cff0cffc333f0fcfc03f33ccf8ff3e03fcc30ff
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 25573355217
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3400c13c334f3cdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc0ff30ccfc3f3f3ccf8ff3e0c3c83cf23c0f803f3
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 101371297
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f3cbc3efccb3323cc8cf2f3f70c133f7c0c00c3c300304332
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 165371297
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cfdf3f403200040c100c3c30f0330c1
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 229371297
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfd00c80c100c3c30f0330c1
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2f0fbf320ccb3323cc8cf2
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 293371297
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc3e000ccf23ccbf32f3c833233f7cfd0304030f0c3c0cc307332
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 421371297
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec00c33233f7cfd33cbc0c0307c3000c0c3030300fd
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 485371297
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c01f004c0c00c0c30f0c3c0c
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3ef0f8cf233f7cfd0cc803e
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 549371297
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fb003f0c833233c8cfdf3f7c0c00c3c300304c32
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 741371297
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0c00c0c30f0c3c0c
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f0f8f32f3f4332cccbf32
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 805371297
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40c1c3040fd3033c0c00c0c30f0c0c01
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc03ec0fbc3efcc8cf20ccb3323ccbcf2
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 869371297
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40c100c3c30f0330c1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 933371297
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f40c100c3c30f0330c1
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfcf23ccbf3233cbc3e
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 1189371297
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ec0cc33233cbcf20304cfd00c3c30f033cfd
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 7717371397
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03c03320c3c8f03efc03000c1000c3f0300c030f0fd
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 20517371397
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf07fccc00307f0ccfcc3030cc0f333f00c033c3fcf0fccc00030fc0c3fc30fc3c3fc0c
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfcfc3f00cfcfcfe3ccf8f0fe3c0fcf03e0f3c833f203cc8fcfd3cff403320c3c8fc3e
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 165371497
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00c33230cbc3233c80c133f7c3c00c3c30c007cfd
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 229371497
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfdc0c80c100c3c30f0f30c1
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcf2f0fbf320ccb3323cc8cf2
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 293371497
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f40c100c3c30f0f30c1
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00fcf23ccbf3233cbc3e
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 421371497
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fcfd0cc8cf2f0f00c100c3c3030f0cfd
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 485371497
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f433233c8c3df0f7c3c00c3c300304cfd
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 549371497
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00c33233c8c3e0304cfd00c3c30f0f3cfd
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 741371497
noncomputable def c1983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1983t⟩
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  decide +kernel
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 805371497
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc330cc8cf230f80c133f7c3c00c3c30f007cfd
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 869371497
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfc320cc8cf20304cfd00c3c30f0f3cfd
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 933371497
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 1125371497
noncomputable def c1987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1987t⟩
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  decide +kernel
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 1189371497
noncomputable def c1988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3333cbc3e33f8cfdf3f7c3c00c3c300304332
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1988t⟩
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  decide +kernel
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 7717371597
noncomputable def c1989tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcff3fffcfc3f0333c0fcf3fcfcfffc3fcf0fcfc00330000c3f030fc3c3f03c
noncomputable def c1989tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33cf33e3fcf80ccf0f3c803320c3c8f3fd03304f0fd3fff4f03e
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1989t⟩
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tl.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tr.values = true := by
  decide +kernel
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 20517371597
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04f0fd0fff3fffc00307f0fc0cff00ff0000c3f030fc0f3f3fc
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3fff8f0ff3cffcf03e3c3f833f203cc830f20ffc8f3fe
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 37379217
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbcfd0cc8cf20307c3d00c3c30f004cfd
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 37387217
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f833233c8cfd00c3c300307cfd
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 1317395257
noncomputable def c1993tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30700c0004cf000c3030f0c3cf0
noncomputable def c1993tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd3307cc133f43fd
noncomputable def c1993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1993tll c1993tlr
noncomputable def c1993trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fcc8332c0c8c32f0cb332
noncomputable def c1993trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cf3ef0f833eccfbf3e
noncomputable def c1993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1993trl c1993trr
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1993t⟩
theorem c1993tll_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tll.values = true := by
  decide +kernel
theorem c1993tlr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tlr.values = true := by
  decide +kernel
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1993tll c1993tlr (by decide +kernel) c1993tll_closed c1993tlr_closed
theorem c1993trl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993trl.values = true := by
  decide +kernel
theorem c1993trr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993trr.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1993trl c1993trr (by decide +kernel) c1993trl_closed c1993trr_closed
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 1317395357
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd3307c010307cc1c030cf0f3c0c3000c3030f0c0c01
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303cf3efcfbc0ff0f803e30f83323ff7ffd33c833e
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 1317395457
noncomputable def c1995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c303c3007c3000c303030c0cf0
noncomputable def c1995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3307cc103f4cfd
noncomputable def c1995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1995tll c1995tlr
noncomputable def c1995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e33cbcf200f8f32fff4332cccbf32
noncomputable def c1995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333ff3e0cfb33e3cf8c0f
noncomputable def c1995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1995trl c1995trr
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1995t⟩
theorem c1995tll_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tll.values = true := by
  decide +kernel
theorem c1995tlr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tlr.values = true := by
  decide +kernel
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1995tll c1995tlr (by decide +kernel) c1995tll_closed c1995tlr_closed
theorem c1995trl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995trl.values = true := by
  decide +kernel
theorem c1995trr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995trr.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1995trl c1995trr (by decide +kernel) c1995trl_closed c1995trr_closed
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 2597395217
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc0ff0c833233c8cfdf3f700100c3c300304c32
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 3877395217
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbcfdc0cb0c100c3c300304cfd
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0fbf320ccb3323cc8cf2
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 5221395217
noncomputable def c1998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0fb00333c8f32fccbcf20cc8cfdf3f40c100c3c30c307332
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1998t⟩
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  decide +kernel
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 5285395217
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbcfd00cb03203070c100c3c300004cfd
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc3ec00ff320ccb3323cc8cf2
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 5349395217
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f403230cb0c100c3c300304cfd
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3ec00ccf2ccc8f32fccbcf2
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 5413395217
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c003c00fcf2fcc8cf2f0fb332f3f4332c304030f0c00c133f4f32
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 5541395217
noncomputable def c2002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3e0cc8cf2c00c0fd33f7c3000c0c300307cfd
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2002t⟩
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  decide +kernel
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 5605395217
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c103f4c0100c0c30f0c3c01
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003303cc3e0cc8cf200fbc3e
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 5669395217
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0f0cc8cf2f0fbcfd30c80c100c3c3033f7c32
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 5733395217
noncomputable def c2005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c003c00fc0333cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2005t⟩
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  decide +kernel
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 5861395217
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40c100c0c30f0c30c1
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0fb033303ccf2ccc8f32fccbcf2
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 5925395217
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0cc80fdc3f4cfd30040c100c0c30f0c30c1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3ec0ccc0ff3c803e3ccbf3233cb03e
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 5989395217
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfd30cb0c100c3c300304cfd
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3ec0cccf2ccc8f32fccbcf2
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 6053395217
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbcfd0ccb0c100c3c300304cfd
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0cfc3efcc8cf2f3cb033
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 6245395217
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323ff7ffd0ff4cfdf3f73fd33040c1c304cf000c3c30f3c3cc1
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc0cff3e00cf00fccfbc3e0cf8cf23ccbf32f3c8f3e
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 6309395217
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033f03ccf2f3cbc3e33f7cfd00c3c300304332
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 6373395217
noncomputable def c2012tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f23c0fbc332c0cc8c3320c3c8f0fdfc3f400c1000c3f030c03040332
noncomputable def c2012tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff3f3fcc0ff330fcfc3f3c3fcff0f300fcf00f3f00cc00f33c3cf03f3
noncomputable def c2012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c2012tll c2012tlr
noncomputable def c2012trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cf30f3fc0cfc033cc0cf00f3f000ffc03ffff3cffccfff30003c00cf
noncomputable def c2012trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcff3f3c3fcfcff3c0fcfc3f3cf3cf0cf3f33cffcf3ccfcf
noncomputable def c2012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246735) c2012trl c2012trr
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2012t⟩
theorem c2012tll_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012tll.values = true := by
  decide +kernel
theorem c2012tlr_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012tlr.values = true := by
  decide +kernel
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c2012tll c2012tlr (by decide +kernel) c2012tll_closed c2012tlr_closed
theorem c2012trl_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012trl.values = true := by
  decide +kernel
theorem c2012trr_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012trr.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246735) c2012trl c2012trr (by decide +kernel) c2012trl_closed c2012trr_closed
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 7717395257
noncomputable def c2013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0f0cc8c32f0c8cf233f70010304c0c00c3c30f033cfd
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2013t⟩
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  decide +kernel
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 7717395457
noncomputable def c2014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef03ccf2f3f433230fbc010304c3c00c3c30f0f0cfd
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  decide +kernel
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 9125395217
noncomputable def c2015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0fbc030cc8c32f0c8cf233f4c3df0f700100c3c300307cfd
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2015t⟩
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  decide +kernel
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 9189395217
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f7032c304c3d00c3c300307c3d
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc3ef00ff320ccb3323cc8cf2
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 9253395217
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f0f4cfdf3f70c100c3c300304c3d
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000f003f00fcf23ccbf3233cbc3e
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
