import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c915M : Machine 4 := unpackMachine4 707063257
noncomputable def c915tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc733cc3cf33f3cc3c333f0cc000c030cccc33033cc
noncomputable def c915tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cbc0cd003cb00f230037c00d003c700f1c0034c0cd
noncomputable def c915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c915tll c915tlr
noncomputable def c915trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccc3f3f0fcc33f3f0fc803f300fcb03f230fcb03f3
noncomputable def c915trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcfcc0ff3c3fcfcff3
noncomputable def c915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c915trl c915trr
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c915t⟩
theorem c915tll_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tll.values = true := by
  decide +kernel
theorem c915tlr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tlr.values = true := by
  decide +kernel
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c915tll c915tlr (by decide +kernel) c915tll_closed c915tlr_closed
theorem c915trl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915trl.values = true := by
  decide +kernel
theorem c915trr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915trr.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c915trl c915trr (by decide +kernel) c915trl_closed c915trr_closed
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 710271257
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2c0fcb00f130337c0cd3cf33f3cc000c033ccccf3000f1
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff3f0fcb000e03fcfcff3
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 719871257
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cd00fcb00cdc03c400cd30334f3ccfcf3033cc000c03030ccf3000f1
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcc003303fcc000e30fcbc3f2c003b0ff3
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 726271257
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcf0f0e00f3b000e3333403f2c30380cf1003c430f103cc00030300c0cc300cf30c0cd
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 735871257
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fcb000e300cc00f1000c330300cf30c0cd
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 2) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 742271257
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cd00fcb00cdc03c400cd30334f3ccfcf3033cc000c03030ccf3000f1
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fcc003e30fcbc3f2c00f8cff3
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 751871257
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f20c334c0cdf033730cd003c4f3ccfcf3033cc000c0f030ccf3300f1
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcf303303fccc03ef0fcb003e0c0cf0ff3
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 2) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 758271257
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc43fcc003c433f103fc0cff0000c0c0f030fc033cc
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf03fe03ffb0ffe03fcb003e30f34cfcd00fcb00fe
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 1987079257
noncomputable def c923tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3333ccc0f300cc00c0c3000330cc
noncomputable def c923tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33700d03370f1ff3003103c400d
noncomputable def c923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c923tll c923tlr
noncomputable def c923trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fcbff200cc3f2cf340f2c3cb3f2
noncomputable def c923trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3c0cf3fcfff3003c3cf
noncomputable def c923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c923trl c923trr
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923tll_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tll.values = true := by
  decide +kernel
theorem c923tlr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlr.values = true := by
  decide +kernel
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c923tll c923tlr (by decide +kernel) c923tll_closed c923tlr_closed
theorem c923trl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trl.values = true := by
  decide +kernel
theorem c923trr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trr.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c923trl c923trr (by decide +kernel) c923trl_closed c923trr_closed
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 9667079257
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040004dba2817bde054ed53af78153b54875e054ed52d0e8153b34025e054ed500048065b1c00000000602d0e80001800012dd16c712f78153b54
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13680003c757da0000f1d5368000a9e17da0002a787b68000a9e17bec002a137afb000a84d026d36ea05409b000a9c14bec002a1361db000a84d
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41607510037) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x68a74834da0000143e1db0153ac20012054db680000ca74834bec054eb09efb0153ac200000194e080003745382026c054eb0bafb0153ac2
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d0eaa757db4da0a9b7badef7aa757dbebdea9d5f6e1d7aa757db0012a9d5f6c097aa757db0000a9b749df680000eabeda00003aad2f7aa757db
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095597679887) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4082366430325) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b74054d536800a6e8a01940018000), (unpackWindows 16 3 5 0xb43b0edbafb3df64bec04dbb683ed04da10ebfaf7bdef4bde04bc0048000), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41607510037) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095597679887) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4082366430325) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 22467079257
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f340ff133fc4c0cd003c4c0f1000c033cc0ff30c3f1
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff00ffc0ffc0fff0ffc80ff300fc833f203fcb003f
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 23747079257
noncomputable def c926tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cc003c433ccccf30f3cccc330f0cc000c030300c333f0cc
noncomputable def c926tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c800f2c03c8c0f2c0334c0cd30037c00d00337c0cd
noncomputable def c926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c926tll c926tlr
noncomputable def c926trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f33cfccc3f3f0fcc33f3c00cc03f3c0fc8c3f2f0fcb03f3
noncomputable def c926trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00fcfff3fffcc003ff3fcc3ff303fcf0ff333fcf3ff3
noncomputable def c926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c926trl c926trr
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c926t⟩
theorem c926tll_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tll.values = true := by
  decide +kernel
theorem c926tlr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tlr.values = true := by
  decide +kernel
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c926tll c926tlr (by decide +kernel) c926tll_closed c926tlr_closed
theorem c926trl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926trl.values = true := by
  decide +kernel
theorem c926trr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926trr.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c926trl c926trr (by decide +kernel) c926trl_closed c926trr_closed
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 707095257
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc83f3c33730d03373cd03c4ccc3f3033000c0c303cc300d
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 710303257
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc4ccc00c000c0c30fcc
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c83f2033b0cd0fc700dcc373cd
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 713503257
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34f3103c403100c0ccc3f30c31
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f2033b3cd0c3730dc3340f2
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 726303257
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383f3cf3730dc3343f203c4c313cc4ccc00c03303f3300d
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 729503257
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc80cecf3730dc3340f203c43313cc4fcc00c0ccc30c700d
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 735903257
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c43313cc4ccc00c0cf03fc0fcc
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc80ce0ccf3cdcc370cd0f340f2
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 745503257
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d3cc40f1003403100c0ccc3f30c31
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f203fb3cdcc34f0dc3340f2
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 758303257
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc80fec33700dcc373cd03c4c313cc4ccc00c03f03f303f1
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 761503257
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f3cf3730dc3343f20fc4f3103c4fcc00c0ccc30c700d
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 764703257
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fcf3cdcc370cd0fc8f3103c4fcc00c0ccc30c700d
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 767903257
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fcf3cdcc370cd0fc8f3103c4fcc00c0ccc30c700d
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 5827111257
noncomputable def c938tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c938tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc370f1c0c733103c73f1
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c938tll c938tlr
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c30f033c3f30ccc0f3003cff233c83f20cc83cdcf34c323cc8033
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tll.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tlr.values = true := by
  decide +kernel
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 8387111257
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cf3ccb3cd30c83f2cc340f1c034ccc00c03303f330cd
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 9667111257
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0fc83f33ccb3cd30c80f2cc340f1c034fcc00c0ccc0cc70cd
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 10947111257
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03730d03c70f1cfc4fccc0c4f0c00c0c0c3333331
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cff203cc3f33cc8cf2cf34c320cc83f2
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 12227111257
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03730dc3c733103c73f13f30f0c3330ff000c0cf03033031
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0f33fc83330fccf3233c8c320f373cd0cc83f2
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 21187111257
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fc83f330cb0cdcf34f32c0340f10fc4ccc00c03f03f3330d
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 22467111257
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff3ccb3cd30c83f2cc343f1c034fcc00c0ccc03c70cd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 23747111257
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcf32cf34c320fcb00dcc34fcc00c0ccc03c70cd
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 1987119257
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f1f3c03f000c3c3003c3ff0
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf330fccfcdc334ccdcf343f2
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 4547119257
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3f300f1c037ff000c3c30f3c0ccc
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf330fcc3f2cf34fcd03c8c33
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 8387119257
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d3330fcc03c7cf000c3c30fcc3ff0
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf330fccfcdc334ccdcf343f2
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 9667119257
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034fcc00c40f1f3c3ff000c3c30fcc0ccc
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc333ccc3f33f340f2c334ccdcf343f2
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 10947119257
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c33ff03033f3000c3c30f3c0ccc
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0fcc30f3cccff230cc0f333c80320ccb3cdc334ccd3f343f2
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 21187119257
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f103c3cf000c3c30fcc3ff0
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc333ccc3f3cf34fcdcc370cd33343f2
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 22467119257
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d3330fcc03c7cf000c3c30fcc3ff0
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30ccf330fccfcdc334ccdcf343f2
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 23747119257
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc34fcc03c700df3c3ff000c3c30fcc0ccc
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30ccf330fcc0f233373cd3f343f2
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 8387135257
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cccfc33ff0cc0303f30000c3303003cc33f30
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1cff30c031003c733cccc3333ccc0cf303fcc
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2333f4c3fd33ff4c0fd33fc4c03d33cf40cfd
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3c0ff300fc83ff2cffc803cf
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 10947135257
noncomputable def c955tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc3330cc0cc33330c0fc3333f0cffc330f0000c33030cf3c3300c
noncomputable def c955tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f4c33d333c4c3f133fc4c031003c43fcc0cf3333cccff30c0f1
noncomputable def c955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c955tll c955tlr
noncomputable def c955trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cb30f203cc83f32cfcc803320ccc8c3fd303f4ccfd33ff73332
noncomputable def c955trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf3333c03cf30f3c0cf303fcc3ff20cfcb33f2cffc80ccf
noncomputable def c955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c955trl c955trr
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c955t⟩
theorem c955tll_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tll.values = true := by
  decide +kernel
theorem c955tlr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tlr.values = true := by
  decide +kernel
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c955tll c955tlr (by decide +kernel) c955tll_closed c955tlr_closed
theorem c955trl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955trl.values = true := by
  decide +kernel
theorem c955trr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955trr.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c955trl c955trr (by decide +kernel) c955trl_closed c955trr_closed
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 21187135257
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c43fcc0cf3333cccff333ff0cc0300ff0000c330300ffc330cc
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ff00fc80ff203fcccffd0c3c8c3fd300f4c0fd03ff730f2
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 23747135257
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f4c0fdcff30c031003c433ccccf33300c000c33030cc3303fcc
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff03fcc03ff30ffc0ff20ffcb30f233ff430f200fcb3ff2
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 710343257
noncomputable def c958tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3000310cf3333cc3cf3330cc3c330c00c000c3000c0c333f0cc
noncomputable def c958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c8c0f2303f7c0fd003c8c03df00f400f1cc0c4f031c03c7303d
noncomputable def c958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c958tll c958tlr
noncomputable def c958trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcfc3f3cc33803f3c0fccc0cef0338c3f200fcb03f2f0fc830ce
noncomputable def c958trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3ccfccf3f3fcfcccff3
noncomputable def c958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c958trl c958trr
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c958t⟩
theorem c958tll_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tll.values = true := by
  decide +kernel
theorem c958tlr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tlr.values = true := by
  decide +kernel
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c958tll c958tlr (by decide +kernel) c958tll_closed c958tlr_closed
theorem c958trl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trl.values = true := by
  decide +kernel
theorem c958trr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958trr.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c958trl c958trr (by decide +kernel) c958trl_closed c958trr_closed
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 713543257
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c43031cc0c4f3cc000c033ccccf33f3cc
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc8c0fdf03f4c03dc03c4003dc00f7303d
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c959tll c959tlr
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcf30cef033830cec0338c3f2f0fc800ce303380ff3
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 726343257
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f1cc0f7f3cc3c0c400f1f0c3033cc000c0030c30c30f3cc
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff30ffcf3ff3f0fc830cef03f403f230fcb30ce
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 729543257
noncomputable def c961tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc4f031fc0c403310cf303fcc000c030cc0f3333031
noncomputable def c961tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c4f0f1fc3c43cf1003c430f103cc43f31cfcc730f1
noncomputable def c961tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c961tlll c961tllr
noncomputable def c961tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f73ff13ffc7fff13cfc7f3f1ff3c433f1ccfc43ff1
noncomputable def c961tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf4f33dfccf40f3d30cf4333d3c0f7f03d00cf7333d
noncomputable def c961tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c961tlrl c961tlrr
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c961tll c961tlr
noncomputable def c961trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f7f0fd333f73cfd303f730fdcfcf4ff3dffcf4f0fd
noncomputable def c961trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8fffdffff40cf2fcff4cffd30ff733fd3cff73ffd
noncomputable def c961trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c961trll c961trlr
noncomputable def c961trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3803ce30f3833cefc3380cce0c33b30ce3c338ccce
noncomputable def c961trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff33ff3bffce00fcc3fcefcf380fce33f3b3fce
noncomputable def c961trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c961trrl c961trrr
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c961t⟩
theorem c961tlll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlll.values = true := by
  decide +kernel
theorem c961tllr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tllr.values = true := by
  decide +kernel
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c961tlll c961tllr (by decide +kernel) c961tlll_closed c961tllr_closed
theorem c961tlrl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlrl.values = true := by
  decide +kernel
theorem c961tlrr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlrr.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c961tlrl c961tlrr (by decide +kernel) c961tlrl_closed c961tlrr_closed
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trll.values = true := by
  decide +kernel
theorem c961trlr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trlr.values = true := by
  decide +kernel
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c961trll c961trlr (by decide +kernel) c961trll_closed c961trlr_closed
theorem c961trrl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trrl.values = true := by
  decide +kernel
theorem c961trrr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trrr.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c961trrl c961trrr (by decide +kernel) c961trrl_closed c961trrr_closed
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 745543257
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff33c3fbf0fe0c3f8c0fd00fcb30fe3c0f400f1cc0f4f031000c033ccfc0c7f03d
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 758343257
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03f7303d003f700f13c0c400f10c0f4f3cc0cf3333cc30f30003000f3303ccf0f33f3cc
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3cc3fbc3f20c3fb03f2f03f403f230fc80ff3
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 761543257
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f4f0fdfc0f4c0fd0c3f400f1cc0f4f031000c033ccfc0c4f03d
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f80ff30c3fb30fe3c3f8f3fdfcff433fd00ff4c3fdccff403f2
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 719951257
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fcb300e300cc00f1000c330300cf30c0fd
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 742351257
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff33c0fbf03e00fc8f0fdfc3f7303e0c3f400f1303f7f030000c0f0300cf3330fd
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 751951257
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03303fcff03e00fcb303e3c0ccc0fd3c3f433cc000c3f030003c7f0fd
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 2) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 761551257
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff300fcb303e003c400300cf30c0fd
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 8387159257
noncomputable def c969tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf033cc0c0f0300c0c0c033300c33030c00c3fcc3ff300fcc000303c0c00f30cfcc3c00c
noncomputable def c969tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcccfc3303ccc0c330ff0cffc30f0cc0fc30cf0cf3c33c30cff030c30c03c333f0c
noncomputable def c969tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c969tlll c969tllr
noncomputable def c969tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c700f1033c7cf31c3cc4cf31003c4c031fff3300310ff3033cc3cf33f3cc3ff300f31
noncomputable def c969tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fdf03f430fdf3cf7c03d33cf4c0fdf3fc70ff133fc7c3f1c0fc4c3f103fc4c03d
noncomputable def c969tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c969tlrl c969tlrr
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c969tll c969tlr
noncomputable def c969trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333cb30f2033cbc0f2f3ff4c0f20c3cbc3fdff3f4c3fdcf3f4ccfdf33f43cfd3f3f4cffd
noncomputable def c969trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330333ffcbfff20ffc8cff2f3fcb3ff2f0fc803f230fc8fcf20f3cb3cf2ff3c80ff2
noncomputable def c969trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c969trll c969trlr
noncomputable def c969trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0fcfc3cff0f3c03ffff3cc03c3f0fcffcc0ff30ffccf3f30cfcf33f3fcfccfff3
noncomputable def c969trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfcff3cffcff3f3c0fcf33f3c3fcf3cf3c33cfccf3cc3cfcf33c03cff0f3ff3cf
noncomputable def c969trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209103) c969trrl c969trrr
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c969t⟩
theorem c969tlll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlll.values = true := by
  decide +kernel
theorem c969tllr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tllr.values = true := by
  decide +kernel
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c969tlll c969tllr (by decide +kernel) c969tlll_closed c969tllr_closed
theorem c969tlrl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlrl.values = true := by
  decide +kernel
theorem c969tlrr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlrr.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c969tlrl c969tlrr (by decide +kernel) c969tlrl_closed c969tlrr_closed
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trll.values = true := by
  decide +kernel
theorem c969trlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trlr.values = true := by
  decide +kernel
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c969trll c969trlr (by decide +kernel) c969trll_closed c969trlr_closed
theorem c969trrl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trrl.values = true := by
  decide +kernel
theorem c969trrr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trrr.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209103) c969trrl c969trrr (by decide +kernel) c969trrl_closed c969trrr_closed
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 9667159257
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d303f4303dcc0f4f03d0cf3000f1000c0f030fc0c0c03d
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ffc03ff03303fcf300f00fcb3033cc3f4f0fdfc3f4f033
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 21187159257
noncomputable def c971tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3330cc0cf33c0cc000c0f0303033030cc
noncomputable def c971tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f4c0fdf03f7003dfcf3000f1c03c4c03d
noncomputable def c971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c971tll c971tlr
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0fffff3cc0ff3ff3f3fcc3ff33ffcf0ff3cc0cc0ff3f0fc803f2c0fc8c3f20c0cccff3
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c971t⟩
theorem c971tll_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tll.values = true := by
  decide +kernel
theorem c971tlr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tlr.values = true := by
  decide +kernel
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c971tll c971tlr (by decide +kernel) c971tll_closed c971tlr_closed
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 22467159257
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3303f00fc80ff3003c400300cf30c0fd
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 707175257
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc83f30ff703dc3f73fd03c4ccc3f303f000c0cf03fc03f1
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 710383257
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43cc00c00cc3330fcc
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20f383fdc0f40fdc3f73fd
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 713583257
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc83ce0ff40fdc3f73fd3fc4cf10fc4fcc00c0ccc03c703d
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 726383257
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f3cff733dc3f43f23fc40f133c4ccc00c03303f3303d
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 729583257
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc83cecff733dc3f40f23fc40f133c4fcc00c0ccc0cc703d
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 735983257
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c4ccc00c0cf03fc0fcc
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce0ccf3fdc0f70fd0ff43f2
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 742383257
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f3c3f73fd0fc8cf13fc4fcc00c0ccc03c703d
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 745583257
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3f20ffb3fd33f43fd3ff703d0fc4ff103c40303330fcc33c70fd
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 758383257
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f3cff703dc3f43f20fc40f133c4ccc00c03f03f30ff1
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 761583257
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fcf3fdc0f70fd0fc8cf10fc4fcc00c0ccc03c4ff1
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 764783257
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f3c3f73fd0fc8cf13fc4fcc00c0ccc03c703d
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 767983257
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f3c3f73fd0fc8cf13fc4fcc00c0ccc03c703d
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 5827191257
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4fcc00c0c3033300f1
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03333c83f23fc83f3
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 8387191257
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf0fcb3fd33c8ff2ccf40f1c0f4ccc00c03303f330fd
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 9667191257
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc83f333cb3fd03c83f2ccf40f1c0f4fcc00c0ccc0cc70fd
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 10947191257
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc733103c70f13330fcc00c0c0c3c33031
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff203cc3f30cc8cf2ccf70fdcff43f2
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 12227191257
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3330fcc3f2cff4cf23fcb0fd03c703d333003033c0ff03f303fd
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 21187191257
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff0fcb3fd33c8ff2c0f40f10fc4ccc00c03f03f330fd
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 22467191257
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc3f2cff4cf23fc83f1c0f4fcc00c0ccc03c70fd
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 23747191257
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff33c83f23fcb03dc3f4fcc00c0ccc03c73fd
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 8387199257
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc7331ff3303103c7cccfc30ccc0c300300cc3c0c3c30fcc
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cff3f3cc3f3ffcfff20fc8ff233cb33dc3f73fdf3c8cf3
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 9667199257
noncomputable def c994tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c7ccc3f33fcc3c33f0c00c0c0cf030ccc
noncomputable def c994tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0cf733d3cf73f1ccc40f1c3c703d
noncomputable def c994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c994tll c994tlr
noncomputable def c994trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33fcbff203cfcf2cff40f233c83f2
noncomputable def c994trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0fccff3ffccccf
noncomputable def c994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c994trl c994trr
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994tll_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tll.values = true := by
  decide +kernel
theorem c994tlr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tlr.values = true := by
  decide +kernel
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c994tll c994tlr (by decide +kernel) c994tll_closed c994tlr_closed
theorem c994trl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994trl.values = true := by
  decide +kernel
theorem c994trr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994trr.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c994trl c994trr (by decide +kernel) c994trl_closed c994trr_closed
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 21187199257
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d03f40f1ff330310fc7ccc0f33c0c00c03f03330fcc
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffff30fccff30ffc3f233cccf20ff73fdf3cbcf3
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 22467199257
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff703d03c43f1c3f4fccff30ccc00c3c0cf333031
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3fcfff30ffccf3f3cfcf2fff4cf20fc83f3
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 710247277
noncomputable def c997tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3033ccccf30f00c000c3000c0c033f00c
noncomputable def c997tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8c032003c700f1000cbc032
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c997tll c997tlr
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff0f3cc3ccf0f3c03ccc0cef033800f30c3cc0ff3
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c997t⟩
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tll.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlr.values = true := by
  decide +kernel
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 713455277
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f230fcb00f1c003403f23cf33f3cc000c033ccccf3000f1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33033bc0ce03fcfcff3
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 713463277
noncomputable def c999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc733cc3cf33f3cc3c333f0cc000c030cccc33033cc
noncomputable def c999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcbc0f200fcb03f2003cb00f2003c700f1c0034c0f2
noncomputable def c999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c999tll c999tlr
noncomputable def c999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccc3f3f0fcc33f3f033803f33003bc00e3033b03f3
noncomputable def c999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcfcc0ff3c3fcfcff3
noncomputable def c999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c999trl c999trr
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c999t⟩
theorem c999tll_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tll.values = true := by
  decide +kernel
theorem c999tlr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tlr.values = true := by
  decide +kernel
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c999tll c999tlr (by decide +kernel) c999tll_closed c999tlr_closed
theorem c999trl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999trl.values = true := by
  decide +kernel
theorem c999trr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999trr.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c999trl c999trr (by decide +kernel) c999trl_closed c999trr_closed
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 713471277
noncomputable def c1000tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33f00c000c0300c3c03033cc
noncomputable def c1000tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8c032c03c7000d000cbc032
noncomputable def c1000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1000tll c1000tlr
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff0f3cc3ccf0f3c03ccc0cef033800f30c3cc0ff3
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1000t⟩
theorem c1000tll_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tll.values = true := by
  decide +kernel
theorem c1000tlr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tlr.values = true := by
  decide +kernel
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1000tll c1000tlr (by decide +kernel) c1000tll_closed c1000tlr_closed
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 713495277
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000d003c430f1033c40330000c0c030330c033cc
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccccce00f3803f2c0c3400cd03334c0ce
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199693) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199693) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 713511277
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cc0ff30c3cc03f230338f0f3300c800f1c0037f00c000c0f00c0cf33c032
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
