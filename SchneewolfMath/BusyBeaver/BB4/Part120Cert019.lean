import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c1935M : Machine 4 := unpackMachine4 1070937357
noncomputable def c1935tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4210631000128418c58f780f282d001803ca0b40c780f282d7bde03ca0b5ef580079540000000c8040c5800795400000000600002000792463d6001e55000000f2611
noncomputable def c1935tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x63de79420f5ef79e5083d7bdf28420f40061e5083d031e79420f40064a1083d031f28420f58f7c21083d001908420f40c7c21083d7bdf08420f58f7ca1083d
noncomputable def c1935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31786545) c1935tll c1935tlr
noncomputable def c1935trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x61e507c2031e7941f098f7ca107c200192841f080c7ca107c27bdf2841f080c7c2107c263df0841f09ef58000a9e03160002a798f58000a9e00190841f09ef7c2107c2
noncomputable def c1935trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62ea0000e0deba800038363de001d729ef780075ca01120000e0def780f27c20018001d7280c780f27c27bde7941f0800600f27c263de03c9f080c780075ca
noncomputable def c1935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715737003970) c1935trl c1935trr
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x791e50942108400038000), (unpackWindows 9 3 5 0x3def63de063c0063deb63d6062c0020000), c1935t⟩
theorem c1935tll_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tll.values = true := by
  decide +kernel
theorem c1935tlr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tlr.values = true := by
  decide +kernel
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31786545) c1935tll c1935tlr (by decide +kernel) c1935tll_closed c1935tlr_closed
theorem c1935trl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trl.values = true := by
  decide +kernel
theorem c1935trr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trr.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715737003970) c1935trl c1935trr (by decide +kernel) c1935trl_closed c1935trr_closed
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 1070945357
noncomputable def c1936tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9d5a97bf9f0f56bdefe7c9d5a04bf9f27568009e7c3d5a04bf9f0f56a5efe7c041a00279f0003bf97e6c0026fe5f9b0003a797e6c000000006000020009e2c00269e5f9b0f568009e7c
noncomputable def c1936tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5f983820008000163813abdfcc3504ea97f30d407abdfcc350001cbf313407a813cc3504ea04f30d400072fcc1d0000000c804000013c811002004f30d407aa5fcc35
noncomputable def c1936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703344205436) c1936tll c1936tlr
noncomputable def c1936trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4ea0025bc807aa7976f2000fcbf2b88f56bdfcfde002604f2b8800800096f23d5a04f3f78003bf98dd60026fe63758003a798dd69d5a0003e9800027989c200269e63758f56a5fcfde
noncomputable def c1936trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2adfa5ef7f3ab7ef7bdfceadf80097f301f6f7f2f8c13dbdfcbe3ab7e04bdfcc13d813cbe301f697f2f8eadf80004830116000120e0df800048301f604f2f8c13da5fcbe3
noncomputable def c1936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32950023922) c1936trl c1936trr
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70464311206) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1cbf1efe25fc0278fe5d3cbbdef4bde04bc0048000), (unpackWindows 10 3 5 0x13a80f5002600427569ead041a001c0020000), c1936t⟩
theorem c1936tll_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tll.values = true := by
  decide +kernel
theorem c1936tlr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tlr.values = true := by
  decide +kernel
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703344205436) c1936tll c1936tlr (by decide +kernel) c1936tll_closed c1936tlr_closed
theorem c1936trl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936trl.values = true := by
  decide +kernel
theorem c1936trr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936trr.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32950023922) c1936trl c1936trr (by decide +kernel) c1936trl_closed c1936trr_closed
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70464311206) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 1070969357
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc03e0ff40f230f830103040cc00c0cf0333033d
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 1070977357
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304ccc00c00ccc330301
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c0f8c3e30cf0f20cf733d03c803e
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 1070985357
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf40c10cf7ccc00c00cc3330301
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03e03c8cf2f3c8c3e
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 1071025357
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c800c100cf40f3d0cf303fcc000c000cc0c3300301
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff33c0ccf0f33cfcc3f3e000f8303e0ccf83033
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 2351041357
noncomputable def c1941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03e30cf0f233040f200f80c1cc04f01c330030c0c00cc0c070c1
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1941t⟩
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  decide +kernel
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 3631041357
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00f8c3303cb0c100cb0f23c04301cc070cc00c00ccc0040c1
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 4911041357
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0fc3cb03203c803e03073013c070cc00c00cc0c070c1
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 16431041357
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03e30cc0f2c307032c3cbf01cc04f01f00403003330cc0c040c1
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 2351521357
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c1c33030100c30300333301
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c3c803ecf04fc103cb03e
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 3631521357
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04f0103070c1c00430100c00ccc333301
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cf0f23f0403203c803e
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 4911521357
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc10c0730100c00ccc330f01
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c3c803e3f0703203cb03e
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 16431521357
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc1fc040c1c304301cc070cc00c00ccf004f01
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3fc0f80fec3f80f2c3cbfc1cf04fc1c0c803e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 2351841357
noncomputable def c1949tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3003cc30f3000cc000c00ff030030c0cc
noncomputable def c1949tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c800c103f040f010c00403010cc043f01
noncomputable def c1949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1949tll c1949tlr
noncomputable def c1949trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff8003e00ff80ff2303c803f230fc8cff2
noncomputable def c1949trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c30cf0cf3c0ff30c3cc03f30cfcc3ff3
noncomputable def c1949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1949trl c1949trr
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1949t⟩
theorem c1949tll_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tll.values = true := by
  decide +kernel
theorem c1949tlr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tlr.values = true := by
  decide +kernel
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1949tll c1949tlr (by decide +kernel) c1949tll_closed c1949tlr_closed
theorem c1949trl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949trl.values = true := by
  decide +kernel
theorem c1949trr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949trr.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1949trl c1949trr (by decide +kernel) c1949trl_closed c1949trr_closed
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 4911841357
noncomputable def c1950tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3301ccc040fcc33f3003013033003cc000c00ff000330c3cc
noncomputable def c1950tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff233fc8c0f200fc8c3f203f04c0320fc073f010030400f2
noncomputable def c1950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c1950tll c1950tlr
noncomputable def c1950trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f300fcc3033cc0cc30f330ff80ffe300f8c0fe00ff8cffe
noncomputable def c1950trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfcff3f30cf0cf3f33cfcffcf300fccfcc0ff30ffcc30cf
noncomputable def c1950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1950trl c1950trr
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1950t⟩
theorem c1950tll_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tll.values = true := by
  decide +kernel
theorem c1950tlr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tlr.values = true := by
  decide +kernel
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c1950tll c1950tlr (by decide +kernel) c1950tll_closed c1950tlr_closed
theorem c1950trl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950trl.values = true := by
  decide +kernel
theorem c1950trr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950trr.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1950trl c1950trr (by decide +kernel) c1950trl_closed c1950trr_closed
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 3628961377
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103330cc00c00f0c3c3001
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30ccf020008302cc0803e
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 16428961377
noncomputable def c1952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c103330cc00c00f0c3c3c01
noncomputable def c1952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c333c0bf02c008302cc0803e
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1952t⟩
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  decide +kernel
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 1069121377
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8c3303040300330302
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 1069281377
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03040300330302
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 15149441377
noncomputable def c1955tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0c330f0cc00f30f00c000c003f003fc000cc
noncomputable def c1955tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e00c080f02000f800c103f303fcc3ff300fc1
noncomputable def c1955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1955tll c1955tlr
noncomputable def c1955trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f30c0ccf033003cc03fe0ccf80f3e0fcf80ffe
noncomputable def c1955trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3ffcc30ff0cffc0ff300fcc33f33cfcc3ff3
noncomputable def c1955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1955trl c1955trr
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1955t⟩
theorem c1955tll_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tll.values = true := by
  decide +kernel
theorem c1955tlr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tlr.values = true := by
  decide +kernel
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1955tll c1955tlr (by decide +kernel) c1955tll_closed c1955tlr_closed
theorem c1955trl_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955trl.values = true := by
  decide +kernel
theorem c1955trr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955trr.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1955trl c1955trr (by decide +kernel) c1955trl_closed c1955trr_closed
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 17709441377
noncomputable def c1956tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x125b567c11d1e7a9b238479ea6c11db65a9b1d8e7b68648639eda192386d96a6c76396da191d8c01d23486300748d00007551280000000c0001001ce24000b6544a218e5b6864
noncomputable def c1956tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x76396a661a18e5a998600496a7dd8010755d46004b6575180127a9f767630003478000738a12000b5628480025444010000031004001544401004000243a18c000d1e
noncomputable def c1956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 310072956) c1956tll c1956tlr
noncomputable def c1956trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x47401e35775b0079d2e16c01e74b8cd0001c0e18c79e1b61090001c0c02801d53b863b6586da386da1b8e763b6586da384749b8e8639ea6618474749b8e11db686e39d8c79e1b6
noncomputable def c1956trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x8d91e7b6ac47c79edab8d9b65b6add6e7b65a385b9ed968c47ed96dab75b96d968e3867b63978e10078e7e3865b639700a9ed956c4765b639711d9ed8e5e16e5b65a3
noncomputable def c1956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 710632795) c1956trl c1956trr
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 126944450950) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x9ed96d1e7b651d5007000), (unpackWindows 6 2 6 0x8637638e111d004000), c1956t⟩
theorem c1956tll_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tll.values = true := by
  decide +kernel
theorem c1956tlr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tlr.values = true := by
  decide +kernel
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 310072956) c1956tll c1956tlr (by decide +kernel) c1956tll_closed c1956tlr_closed
theorem c1956trl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956trl.values = true := by
  decide +kernel
theorem c1956trr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956trr.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 710632795) c1956trl c1956trr (by decide +kernel) c1956trl_closed c1956trr_closed
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 126944450950) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 18989441377
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e0c080c10f0403e3f33ccc0f300cc00c03f03333fcc
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffff330fccff0fcccf3f3cfc330ff8c3303ccff3
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 1069761377
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33e30ccf33030430200c00cc0f3003e
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 2350241377
noncomputable def c1959tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x89b00f28b0012875ca2c089c1d6b9240130b5ae49089c2d6b9240008001e49089c00eb9240000000060000049871800001263c60004c1d6b924
noncomputable def c1959tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2498748e0009263d2380449e51c590112b947164002000048e0000c38c80400031e32010128b5ca2c089b2d728b00000000c8040022e51c51
noncomputable def c1959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591394187440) c1959tll c1959tlr
noncomputable def c1959trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1e4c3830000b931e4c0022d726620112b5c998804480003830130b5c931889c2d724c6227003c931804c1d724c6227075c93180449d72662
noncomputable def c1959trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x984ad6b5cb4e12b5ad72d38480eb5cb261275ad72d3849d6b5cb0112b932cfd38480075cb0112b932c7c0022e4ca2701127932cfc98480eb5cb
noncomputable def c1959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18419600159) c1959trl c1959trr
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 992786) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5ae475c8079498f5c9879316b59d6b01d7261c0038000), (unpackWindows 5 3 5 0x1138013002240020000), c1959t⟩
theorem c1959tll_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tll.values = true := by
  decide +kernel
theorem c1959tlr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tlr.values = true := by
  decide +kernel
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591394187440) c1959tll c1959tlr (by decide +kernel) c1959tll_closed c1959tlr_closed
theorem c1959trl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959trl.values = true := by
  decide +kernel
theorem c1959trr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959trr.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18419600159) c1959trl c1959trr (by decide +kernel) c1959trl_closed c1959trr_closed
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 992786) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 4910241377
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30230308c0023300803020333000c1000c000f00033003c1
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f0cc3c3c330cccc300f033f83033000f80c3e003f80c33
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52418) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52418) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 16430241377
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x251c748e000003d1c4889cc5b49390000e38c80489c80f4939000800012380449d51d640112d5475900020007a240000000060000051c71800008a8b69700000003201
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12e7545bac04bb5516eb0112da3b27c89c80ea8cb227316aa32c0001e8e3830000da38e0d3992a2d5520008a8eae99399000755201120000e0c0449e8ec9f
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73090834) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8b6803d1aa89d516d1c7a39516c5aa01d5471c0038000), (unpackWindows 4 3 5 0x227202240020000), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73090834) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 17710241377
noncomputable def c1962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c1962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cfbfc20c0bf02f30803e
noncomputable def c1962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1962tll c1962tlr
noncomputable def c1962trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf300ccc33f3f83fefffbc33
noncomputable def c1962trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c1962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1962trl c1962trr
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1962t⟩
theorem c1962tll_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tll.values = true := by
  decide +kernel
theorem c1962tlr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tlr.values = true := by
  decide +kernel
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1962tll c1962tlr (by decide +kernel) c1962tll_closed c1962tlr_closed
theorem c1962trl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962trl.values = true := by
  decide +kernel
theorem c1962trr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962trr.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1962trl c1962trr (by decide +kernel) c1962trl_closed c1962trr_closed
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 18990241377
noncomputable def c1963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c1963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffbf3e03f833e0f0430200f8f3e
noncomputable def c1963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1963tll c1963tlr
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3f3ccff3fcccc33f0ccf3333ccc3f
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1963t⟩
theorem c1963tll_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tll.values = true := by
  decide +kernel
theorem c1963tlr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tlr.values = true := by
  decide +kernel
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1963tll c1963tlr (by decide +kernel) c1963tll_closed c1963tlr_closed
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 1070577377
noncomputable def c1964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cc03203343cd0cc80010304cf000c0c30033000d
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1964t⟩
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  decide +kernel
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 1070609377
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf30cf833200f8c3303040cc0f30cf000c03303fc03cd
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 1070657377
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f4c3d03070c1f0f40ccc330cf000c0c30f3c3c01
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c33ccc8f32fccbffdc0cb3fdf3f43fd3ff4332
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 1070721377
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33fccb3323cc803ef3070c133070cc00c00cc0304332
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 12590881377
noncomputable def c1968tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c1968tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e03fbc3e33c8ff200f833e
noncomputable def c1968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1968tll c1968tlr
noncomputable def c1968trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3f0ccf33fff803330cff33
noncomputable def c1968trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c1968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1968trl c1968trr
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1968t⟩
theorem c1968tll_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tll.values = true := by
  decide +kernel
theorem c1968tlr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tlr.values = true := by
  decide +kernel
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1968tll c1968tlr (by decide +kernel) c1968tll_closed c1968tlr_closed
theorem c1968trl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968trl.values = true := by
  decide +kernel
theorem c1968trr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968trr.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1968trl c1968trr (by decide +kernel) c1968trl_closed c1968trr_closed
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 15150881377
noncomputable def c1969tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3b77d7bdefc3c3b77d001efc3c3b77d03defc3c3b77d00000c3c00000000001803b77d00000c240000400009a2c3b77d0000fc3c
noncomputable def c1969tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x22d00009a6c000ed03defa5c000ed7bdefa5c000077bdefa4c00000025efa4c0000703defa4c000007bdefa4c000ed001efa5c
noncomputable def c1969tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 73015687756) c1969tlll c1969tllr
noncomputable def c1969tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x134892000007bdf4382000040000058e000000000320101dbb001efa7c01dbb03defa7c01dbb7bdefa7c000004bdf4382
noncomputable def c1969tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xed7bdefdbe000ed001efdbe000ed03defdbe000077bdf49b60022d00000da600011001349b60000703df49b6000ed0012fdbe
noncomputable def c1969tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2078230942) c1969tlrl c1969tlrr
noncomputable def c1969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32688996153980) c1969tll c1969tlr
noncomputable def c1969trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1dbb00018ff6000ed03df4bee000ed7bdf4bee000077bdef6d200011000096d200007025ef6d20000703def6d2000ed001f4bee
noncomputable def c1969trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1dbb03defebf01dbb0000febf01dbb001efebf045bb0000048301dbb03df8ff601dbb7bdf8ff60008b0000048301dbb00009ebf
noncomputable def c1969trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32688998158326) c1969trll c1969trlr
noncomputable def c1969trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3b77f7bdef7e33b77f001ef7e33b77f03def7e33b77f000007e3000f37bdef7d301db77bdef7d33b77f0000f7e301db703def7d30001303def7d3000f303def7d3000f3001ef7d300233000097d301db70000f7d3000130012f7d301db7001ef7d3000137bdef7d3
noncomputable def c1969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32691074301631) c1969trl c1969trr
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 39799238) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x7bdef03def025ef001ef0012f0000f0000900000), (unpackWindows 7 4 5 0x1dbb000110022d000ed000070000400000), c1969t⟩
theorem c1969tlll_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969tlll.values = true := by
  decide +kernel
theorem c1969tllr_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969tllr.values = true := by
  decide +kernel
theorem c1969tll_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 73015687756) c1969tlll c1969tllr (by decide +kernel) c1969tlll_closed c1969tllr_closed
theorem c1969tlrl_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969tlrl.values = true := by
  decide +kernel
theorem c1969tlrr_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969tlrr.values = true := by
  decide +kernel
theorem c1969tlr_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2078230942) c1969tlrl c1969tlrr (by decide +kernel) c1969tlrl_closed c1969tlrr_closed
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32688996153980) c1969tll c1969tlr (by decide +kernel) c1969tll_closed c1969tlr_closed
theorem c1969trll_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969trll.values = true := by
  decide +kernel
theorem c1969trlr_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969trlr.values = true := by
  decide +kernel
theorem c1969trl_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32688998158326) c1969trll c1969trlr (by decide +kernel) c1969trll_closed c1969trlr_closed
theorem c1969trr_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969trr.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32691074301631) c1969trl c1969trr (by decide +kernel) c1969trl_closed c1969trr_closed
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 3) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 39799238) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 25390881377
noncomputable def c1970tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c03f00333ccc
noncomputable def c1970tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf803e0cc8cf23fcbc3e
noncomputable def c1970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1970tll c1970tlr
noncomputable def c1970trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cfcf30fccc33f3f83fefffbc33
noncomputable def c1970trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1970trl c1970trr
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1970t⟩
theorem c1970tll_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tll.values = true := by
  decide +kernel
theorem c1970tlr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tlr.values = true := by
  decide +kernel
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1970tll c1970tlr (by decide +kernel) c1970tll_closed c1970tlr_closed
theorem c1970trl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970trl.values = true := by
  decide +kernel
theorem c1970trr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970trr.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1970trl c1970trr (by decide +kernel) c1970trl_closed c1970trr_closed
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 2351361377
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c100f0433c10c304cccc0030730c130330ccf000330c0f0000c0c030033c00ccc
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c3033cc0cf300f033f800fe303f8003e0cccb3332300f8ccfe
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 16431361377
noncomputable def c1972tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x131549ed954bc5527b6550044b64fc448aaed93f11000249ed9540008001e4900449e4fc44000000006000001e4f1800000d93c6022ab9e4fc44
noncomputable def c1972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2364f48e000003c9e49578c9ed549000800012380021e4f48e2262001d5255788007549bc54001e57000000032010001278c804898c9ed549
noncomputable def c1972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311307233628) c1972tll c1972tlr
noncomputable def c1972trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1315364fbb6bc54d93eed9578bdb27aa4c54793eedaf151e4fbb6226203c9ea957880f27aa4c540002e7af150000b9e000927e2a98898bdb27aa
noncomputable def c1972trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ab64f6e38aaad93db8e2abbdb28bf012a793db8e2aa9e4f6e3011203ca2fe2ab80f28bfbc5527e2b7804480003838aae0000e0c044bdb28bf
noncomputable def c1972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311384767198) c1972trl c1972trr
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64694162) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf6c8079364f3c9f27b40038000), (unpackWindows 8 3 5 0x8aaeabc4898de2a4c5402240020000), c1972t⟩
theorem c1972tll_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tll.values = true := by
  decide +kernel
theorem c1972tlr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tlr.values = true := by
  decide +kernel
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311307233628) c1972tll c1972tlr (by decide +kernel) c1972tll_closed c1972tlr_closed
theorem c1972trl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trl.values = true := by
  decide +kernel
theorem c1972trr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trr.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311384767198) c1972trl c1972trr (by decide +kernel) c1972trl_closed c1972trr_closed
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64694162) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 17711361377
noncomputable def c1973tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c1973tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cfbff20ccbf32f3c803e
noncomputable def c1973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1973tll c1973tlr
noncomputable def c1973trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc33f3f83fefffbc33
noncomputable def c1973trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c1973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1973trl c1973trr
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1973t⟩
theorem c1973tll_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tll.values = true := by
  decide +kernel
theorem c1973tlr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tlr.values = true := by
  decide +kernel
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1973tll c1973tlr (by decide +kernel) c1973tll_closed c1973tlr_closed
theorem c1973trl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973trl.values = true := by
  decide +kernel
theorem c1973trr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973trr.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1973trl c1973trr (by decide +kernel) c1973trl_closed c1973trr_closed
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 18991361377
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8f3efcf803e0f043320cfbfcc0f30fcc333003003c00ccf3300c1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3f3ccff3fcccc33f0ccf3333ccc3f
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 1071521377
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33e30ccf33030433200c00cc0f3003e
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 2351841377
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x320c0c800c1003300ccc03f040c0c33030000c000c003f030030c30c
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf003cc0cf30033c30330f0cc0c3e00cc8003e00ff83333
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 4911841377
noncomputable def c1977tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89b2d6b944012875ae51089b1d6b9440128b5ae51000200079240000000060000049a718000012cbc60089b00eb944
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b5cb34800000f2692226c03ca2d800249a748e0000d38c80400065e3201000800012380024b2f48e
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1977tll c1977tlr
noncomputable def c1977trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x449e4db1f01120000e0c0001e4d3830000b965e4c04a2d728e60112b5cb36804a1d728e6226c75ca39889b2d728e6
noncomputable def c1977trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4da2b5ad72d3689d6b5cb2522b5ad72d36880eb5cb0112b966cfd36880075cb252203ad72c9489d6b5cb
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 585472551) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18418707674) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5cb2b5c8eb900f2965e79356b59d6b01d7269c0038000), (unpackWindows 5 3 5 0x1136012802240020000), c1977t⟩
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tll.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlr.values = true := by
  decide +kernel
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trl.values = true := by
  decide +kernel
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trr.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 585472551) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18418707674) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 15151841377
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33203cc800c10f33003cc03f04ff0c00330f00c000c003f03cc3030cc
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff0f3fc0cf33fccc30f30f3cc30333c0cc033e0c0f83c3e00ff8f333
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 17711841377
noncomputable def c1979tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c03f003303cc
noncomputable def c1979tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cfbff20ccbf32f3c803e
noncomputable def c1979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1979tll c1979tlr
noncomputable def c1979trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3303cccf330cfc33f3f83fefff8f33
noncomputable def c1979trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c1979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1979trl c1979trr
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1979t⟩
theorem c1979tll_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tll.values = true := by
  decide +kernel
theorem c1979tlr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tlr.values = true := by
  decide +kernel
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1979tll c1979tlr (by decide +kernel) c1979tll_closed c1979tlr_closed
theorem c1979trl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979trl.values = true := by
  decide +kernel
theorem c1979trr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979trr.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1979trl c1979trr (by decide +kernel) c1979trl_closed c1979trr_closed
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 18991841377
noncomputable def c1980tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c03f00333ccc
noncomputable def c1980tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffbf3e03f833e0f0433200f8f3e
noncomputable def c1980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1980tll c1980tlr
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3f3ccff303cfc333ccff3333ccc3f
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1980t⟩
theorem c1980tll_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tll.values = true := by
  decide +kernel
theorem c1980tlr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tlr.values = true := by
  decide +kernel
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1980tll c1980tlr (by decide +kernel) c1980tll_closed c1980tlr_closed
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 2348801397
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c100f0433c10c304cccc0030730c130330ccf000330c0f0000c0c030033c00ccc
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c3333ccccf300fcc0ccccfe0c0ccc0fe300f800fe033f80333
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 3628809397
noncomputable def c1982tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x8b3bed3ff00008b7bed3ff022f8c3bdefb6c22f8c7bdefb6c0008b01ed3ff022f8c00007b6c22f8c000efb6c00000b4d1589000000000001800000001ed31800000400007b2c22f8c01defb6c
noncomputable def c1982tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x47da7fc2d0117c000076590117c3bed36210117c7bed3621000043da7fc2d000003da63201000009a2b1201000983bed347c000987bed347c00000000032010117c01ed3621
noncomputable def c1982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 652867351676) c1982tll c1982tlr
noncomputable def c1982trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x117c000f69b30117c01df69b30008b000003835f19b0000038300000000f699322f8c01df6dce22f8c3bdf6dce00004b4d155c60000401ed358e22f8c00000d9e22f8c000f6dce22f8c7bdf6dce
noncomputable def c1982trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x43da68ae3000047da68ae35f19b01def7db5f19b3bdef7db5f19b7bdef7db0008b7da68e575f19b000077db0117c7bdf69b30008b000f6e4f0008b3da68e575f19b000ef7db
noncomputable def c1982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 19225278114227) c1982trl c1982trr
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 17179870606) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 5 0x7bdf63bdf601df6000f6b4d157bed33bed301ed37bdef3bdef01def000ef7da683da680000700000), (unpackWindows 5 4 5 0x117c22f8c0008b0000400000), c1982t⟩
theorem c1982tll_closed : every (GhostNGram.checkLocal c1982M c1982S 3) c1982tll.values = true := by
  decide +kernel
theorem c1982tlr_closed : every (GhostNGram.checkLocal c1982M c1982S 3) c1982tlr.values = true := by
  decide +kernel
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 3) c1982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 652867351676) c1982tll c1982tlr (by decide +kernel) c1982tll_closed c1982tlr_closed
theorem c1982trl_closed : every (GhostNGram.checkLocal c1982M c1982S 3) c1982trl.values = true := by
  decide +kernel
theorem c1982trr_closed : every (GhostNGram.checkLocal c1982M c1982S 3) c1982trr.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 3) c1982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 19225278114227) c1982trl c1982trr (by decide +kernel) c1982trl_closed c1982trr_closed
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 3) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 17179870606) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 3628817397
noncomputable def c1983tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d259e8fff04618001e9b17c60007a6c01167a3ffc09641e8f8e0000000006000001e8f1800008001e8b25641e8f8e0
noncomputable def c1983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c8c000765195a547fecb496400f4c3d959003d30f400251ffb2d0001478c80404b51f1921b4ad47c648496951ffb2d
noncomputable def c1983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1983tll c1983tlr
noncomputable def c1983trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25691e8f5c6461800036797c60000d9e25a47a3d718002000058e92f8001d94404b1e8f47db4ac7a3d1f40021e8f58e
noncomputable def c1983trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb49603d38fe4be00f47b3011603d38fec8c00f47b3c3360000e0f8cd8000383000003d1e4c8be00f47b3
noncomputable def c1983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265091) c1983trl c1983trr
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600758580817) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e87a3c0038000), (unpackWindows 15 3 5 0x125f08be5918b4ac025a56912d25f188c32d25808b95904b200020000), c1983t⟩
theorem c1983tll_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tll.values = true := by
  decide +kernel
theorem c1983tlr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tlr.values = true := by
  decide +kernel
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1983tll c1983tlr (by decide +kernel) c1983tll_closed c1983tlr_closed
theorem c1983trl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983trl.values = true := by
  decide +kernel
theorem c1983trr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983trr.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265091) c1983trl c1983trr (by decide +kernel) c1983trl_closed c1983trr_closed
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600758580817) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 3628825397
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8420e6de09489a00075390120e6de09400039a32010008e6de09490839b782584127736f400449dcdbd024127736f400020007724000000006000001dcd1804d14001dd300000003201
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x241203ba8de10480eea37826803b9aac00000ee693226803b9aac04480eea3701120000e0c9081dcd4de84207735379345000099e000800012380021dcd48e0120773537a8a98000383
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2240362345785) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1dc77340038000), (unpackWindows 11 3 5 0x104d089a4210242002413454209241202240020000), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2240362345785) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 3628849397
noncomputable def c1985tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x109aa2ef5921166b31d88bbd800425d9b1a5600004c697e454004247631a56042568bbb2f6800013593940900000c6948b1000010000740900000e50343000000000000c0000001d03430000001f90d0c00959a0001d83c
noncomputable def c1985tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6b3db57668b14959a622eeccd1095b1a5f6a444256d64e5a4100427bb2fa965acf6007622c5000126c6948940000a522c401000118c694894000040d0c4012566bbd5d9bd000000000c401000024343100442560001da41
noncomputable def c1985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 394395948465112) c1985tll c1985tlr
noncomputable def c1985trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1d0344c000093940d130042400001c0c426a8bbb21be2566bbd64f799668f00000703256698c69cdf8959a00000f1e000131a5254b80004e503490e000100000243800041d03490e00011f90d2438959a9b1a737e
noncomputable def c1985trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x9aa1622ef5b326a8668bbd6cd66b3766c76a759af62ef5764d66b31d8c76a700427bd64e6ac01159b1a5f4b1095801d8c5ac0109a5f916370042401d058dc010993941637004558c697d2c4256d5d9b16b
noncomputable def c1985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2784562451) c1985trl c1985trr
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164491244268749) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 3 6 0x268bb622ef59398bbd5d9b11d8c62eec9b1a58c69d5d9bbd64a5f91d9a21d88b1a5fef57401d8c694a4e5000741f90de5034740d0001c0000), (unpackWindows 7 3 6 0x166b3109a8959a109580109000100000), c1985t⟩
theorem c1985tll_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tll.values = true := by
  decide +kernel
theorem c1985tlr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tlr.values = true := by
  decide +kernel
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 394395948465112) c1985tll c1985tlr (by decide +kernel) c1985tll_closed c1985tlr_closed
theorem c1985trl_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985trl.values = true := by
  decide +kernel
theorem c1985trr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985trr.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2784562451) c1985trl c1985trr (by decide +kernel) c1985trl_closed c1985trr_closed
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164491244268749) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 3628873397
noncomputable def c1986tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc806ce49e0dcd801139937362ce4e64dcd80008001e0913650007854000000006000001e0d180000199346000449e0dcd8
noncomputable def c1986tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c9b41b9749226c001d505c9b0007541226d06e5d2400249b99250001268c80400241b99254d9d06e649536749b9925
noncomputable def c1986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68825601) c1986tll c1986tlr
noncomputable def c1986trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2caa80003834d9c7835399367664d4e601120000e0c002664d48e726d26e5d24002000048e000878352393650000a9e
noncomputable def c1986trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c9b37326bb0112dccacdece4b732b37226cdcc9aec04480f0b370000dcc9a4c89b00f06ab726c03c1aaece480f0b37
noncomputable def c1986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 984723) c1986trl c1986trr
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591440615241) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x937306e5b9900f0cc9a78340038000), (unpackWindows 8 3 5 0x726c44d936726cab39202240020000), c1986t⟩
theorem c1986tll_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tll.values = true := by
  decide +kernel
theorem c1986tlr_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tlr.values = true := by
  decide +kernel
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68825601) c1986tll c1986tlr (by decide +kernel) c1986tll_closed c1986tlr_closed
theorem c1986trl_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986trl.values = true := by
  decide +kernel
theorem c1986trr_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986trr.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 984723) c1986trl c1986trr (by decide +kernel) c1986trl_closed c1986trr_closed
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591440615241) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 3628905397
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8c62e6de29489a00075390122e6de29400039a32010008e6de294918b9b78a58c527736f400449dcdbd024527736f400020007724000000006000001dcd1804d14001dd300000003201
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x245203ba8de31480eea378a6803b9aac00000ee693226803b9aac04480eea3701120000e0c9189dcd4de8c627735379345000099e000800012380021dcd48e0122773537a8a98000383
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377801299257) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1dc77340038000), (unpackWindows 11 3 5 0x114d089a4631246202453454629245202240020000), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377801299257) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
