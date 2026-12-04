import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1003M : Machine 4 := unpackMachine4 713535277
noncomputable def c1003tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3033ccccf30f00c000c030300c033f00c
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc8c032f00c800fd003c700f1c00f700fd
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1003tll c1003tlr
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff0f3cc3ccf0f3f0338c3f2f0fc8c0ce0c3cc0ff3
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1003t⟩
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tll.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlr.values = true := by
  decide +kernel
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 713543277
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fcb003dc03c4003d00fcbf3cc0c0c733cc000c033cc3cf3000f1
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccc0ce0033b00cef0338cff3
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 713575277
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc7003d003c433f103fc4cff00cf30c3f0000c0c0f003fc03fcc
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfce03fccc0ce30f380fcec3ff403f200ff703fd03ff40ff2
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 713591277
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfccc0ce00fcbc00e0cfccc0f2003c7003d0cf3000303c333f0ccc00c7c0f2
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 713599277
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c800f1c00f7f00c000c3300c3c03033cc
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccf0f3fc3cc30f300fc8c0ce303cf30f3
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 1999847277
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcb00f100fcb03f23cf33f3cc000c033ccccf3000f1
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003f3ff33ffcffff333fcfcff3f03380ff3c3fcc3ff3
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 4559847277
noncomputable def c1009tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33f00c000c0300c3c03033cc
noncomputable def c1009tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcb03f230fcbc032c03c40032300c803f2
noncomputable def c1009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1009tll c1009tlr
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003cfff3fffcc3ff333fcfcff3cffcc0ff33c3cff0f30c3cfc0ce003cf00f3cc3cf0ff3
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1009t⟩
theorem c1009tll_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tll.values = true := by
  decide +kernel
theorem c1009tlr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tlr.values = true := by
  decide +kernel
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1009tll c1009tlr (by decide +kernel) c1009tll_closed c1009tlr_closed
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 8399847277
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2003c430f1033c40330000c0c030330c033cc
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f030f0033f000f3333803ce03fcf0c0f
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 10959847277
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcf000f3c3ccc0ce0c3cff0f3f00c800f1300cbf00c000c0f00c0cf3003f2
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 16079847277
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f20033b03f2c03c403f230fcbf3cc0c0c733cc000c033cc3cf3000f1
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003fcffccfff3fffcccff3f3fcc0ff33033bc0cec3fcc3ff3
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 21199847277
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc403f2003c433f103fc4cff00cf30c3f0000c0c0f003fc03fcc
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffc3fff00ff00fff03ff33f380ff330338c3ce03f3b003f
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 22479847277
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc80ff133fc403f2003c4c0f1000c033cc0ff30c3f1
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff00ffc0ffc0fff33f380ff30ffc8c0ce30f3b003f
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 25039847277
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c800f1300cbf00c000c3300c3c03033cc
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fff0f303fcf30f330338c0f30c3ccf0f3
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 726255277
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd0333433cc00c3030cc003c4300c3c0303330000c0303000033f00c
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c3ccf0f3fc3ccc00e3033800f2300cbc03200fc800f3
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 726263277
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c433103c4ccc00c0c303cc0fcc
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc3b0cecf383f20c340cd03cb00e
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 726271277
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3ce0c3800ec03b30e0334fcc03c4f3000c0c3033303f2
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 726295277
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf383f3cc383f2c03b0ce03c4ccc3f3033000c0c303cc00cd
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 726303277
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3cec0380f20fcb30e03c4fcc0cc4f3000c0c3033300cd
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 726311277
noncomputable def c1021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0cf030f3000c0c30f0c3f30
noncomputable def c1021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320334ccdf337fcc3333ccc3f300f1
noncomputable def c1021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1021tll c1021tlr
noncomputable def c1021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ec03830ecc383f20ccb332c3cb3f2
noncomputable def c1021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3c33b3ce03cfcf3
noncomputable def c1021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1021trl c1021trr
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021tll_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tll.values = true := by
  decide +kernel
theorem c1021tlr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tlr.values = true := by
  decide +kernel
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1021tll c1021tlr (by decide +kernel) c1021tll_closed c1021tlr_closed
theorem c1021trl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021trl.values = true := by
  decide +kernel
theorem c1021trr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021trr.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1021trl c1021trr (by decide +kernel) c1021trl_closed c1021trr_closed
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 726319277
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30cf000c0c303cc0ff0
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ce0ccf30e0f343f2c03b0ce
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 726335277
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdff300f1f333f0c3330fccf033f303033c3000c0c303cc0f0c
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333cf0cecf3bcf3c0383f2cfcb332f3f7032c3cb30e
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 726343277
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f10c30ccc00c0c303cc0fcc
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0fcf0ce333b3ce0fcb00e3cf40fd03cb30e
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 726351277
noncomputable def c1025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0cf030f3000c0c30f0c3f30
noncomputable def c1025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203f4cfdf3f7fcc3333ccc3f300f1
noncomputable def c1025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1025tll c1025tlr
noncomputable def c1025trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ec038c0ef0383f20ccb332c3cb3f2
noncomputable def c1025trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3fc3b0cecf38cf3
noncomputable def c1025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1025trl c1025trr
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1025t⟩
theorem c1025tll_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tll.values = true := by
  decide +kernel
theorem c1025tlr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tlr.values = true := by
  decide +kernel
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1025tll c1025tlr (by decide +kernel) c1025tll_closed c1025tlr_closed
theorem c1025trl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025trl.values = true := by
  decide +kernel
theorem c1025trr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025trr.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1025trl c1025trr (by decide +kernel) c1025trl_closed c1025trr_closed
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 726375277
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3cec0380fd0fcb30e03c4ccc3f30f3000c0c300fc03f1
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 726383277
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf383f3cc383f2c03b0ce0fc4fcc03c4f3000c0c3033300fd
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 726391277
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0fcf30e0fcb00ec338fcc03c4f3000c0c3033300fd
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 726399277
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0fcf30e0fcb00ec338fcc03c4f3000c0c3033300fd
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 729447277
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3cecc383f2c0380ce03c43313cc4fcc00c0ccc30c40f2
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 5852647277
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332003c4c032f00cbf00c000c0300c3c03033cc
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0ff300c3cf0f33033800f30c3cff0f3
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 8412647277
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cfc33b00ecc3b3ce3cc80f130c8ccc00c03303f303f2
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 9692647277
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcf383f3cc383f2c03b0ce3cc80f130c8fcc00c0ccc0cc40f2
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 18652647277
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f033fff0f330338f0f303fcfc0320ccc833cc000c3f00c003c403f2
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 21212647277
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf383f3cc383f2c03b0ce30c80f10fc4ccc00c03f03f30f32
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 22492647277
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ffc33b00ecc3b3ce3cc83f130c8fcc00c0ccc03c43f2
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 735863277
noncomputable def c1037tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c40031c00c4f3cc0cf3333ccfcf30f0cc0c33330cc3c3c000303c0c3f030fc3c3f0cc
noncomputable def c1037tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c800f2c03c8f3cd0cf3733cdfcf34f0cd0c33730cd30337000d30037c00df0337f0cd
noncomputable def c1037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1037tll c1037tlr
noncomputable def c1037trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccf33333cccff033cc0ccf0330cccfc0cef0038c0cef0fc803f2c0fc8c3f2300383033
noncomputable def c1037trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcfcf33f33cfcfc3f3c0fccc3f30cfcc0ff3
noncomputable def c1037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1037trl c1037trr
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1037t⟩
theorem c1037tll_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tll.values = true := by
  decide +kernel
theorem c1037tlr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlr.values = true := by
  decide +kernel
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1037tll c1037tlr (by decide +kernel) c1037tll_closed c1037tlr_closed
theorem c1037trl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trl.values = true := by
  decide +kernel
theorem c1037trr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trr.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1037trl c1037trr (by decide +kernel) c1037trl_closed c1037trr_closed
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 735895277
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3330fcc03c7ff000c3c30f3c030c
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333ccf0ce03c83f2c03b3ce
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 735903277
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34fcc00c40f1f3c3ff000c3c30fcc0ccc
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3ce30ccf33c03b30e3f340f20fcb0ce
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 735975277
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f133303cc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f3cf38c330ccc0cec3383f20ff4ffdc0383ce
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 735983277
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3f300f10fc7ff000c3c30f3c0ccc
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333ccf0ce3ff43f2c03b3ce
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 735991277
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc330cccf33c3383ce3ff43f2c03b3ce
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 742247277
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff33c3cff0f30c3cc03f2303fb30f3300c833cc003c4f00c000c3300cfc033c032
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 745455277
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc33730f1003c430f1cc034f00cfc030c00c000c0c030cc03033cc
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cc0ff30c3cf30f33c3cc03fe30ff803f2300cbc032303f8c0f3
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 745503277
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00dcc0c400f1000340031000c030cc0cf303031
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccc0fe00fccc03ecc03400f200fc800fe
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 745583277
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff433fdcc0f4c0fdcc3f433f103fc43fcc000c033cc003c43ff1
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffe03fccc0fe30ff80ffecfff403f203ff4cffd0fff40ff2
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 21228647277
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fc8f032003c700f100fc8f3cc0cf3333cc30f30003000f3303ccf0f33f3cc
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fffffcc30ffcffcfcff30ffccfff3c3fcfc0fe03fcf00fecc0f800fe303f8cff3
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 2031847277
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00cb30f1003c430f1c00c8f00cfc030c00c000c0c030cc03033cc
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cffc3cc0ff3cc03c30f3cc3ccc3fe303f803fe303ccf0f3
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 4591847277
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300ffc3cc0ff3cc3ccc0fe0c3ccf0f3f00c800f1300cbf00c000c0f00c0cf3003f2
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 8431847277
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320cf3000f1c00c8f00c000c0c00ccc033f00c
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300f3c3cff0f303fcc30f300fc8c0fe303cf30f3
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 16111847277
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03fcc0fcf03ffc3fb30fe3c3f80ff3303f800f100fc8f031000c033ccfc0c430fe
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 23791847277
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3303f303f80ff3003c400300cf3003f2
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 758255277
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccc0f30fcc0fc0ff000c00f033c00cc
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3f83fecffb03e0f343f200f80fe
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 758263277
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0fecff83f20f340f2c0f800d00c40f1333003033c0ff03f300cd
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 758271277
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fecff80fe0fcb03ec3f83f13f300f13fc003033c03f033303cd
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 758295277
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83f3ccf83f2c0fb0fe03c4ccc3f30cf000c03303fc03cd
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 758303277
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c3fb3fec0f80f20fcb33e03c4fcc0cc4ff000c0cf033303cd
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 758311277
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf3c0ff000c00f033c3ff0
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0fc43cd3f37fcc3333ccc3f300f1
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cf83f20ccb332c3cb3f2
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3fcfb0fecff8cf3
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 758319277
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330fcf0fe0fcb03ecff8fcc03c4ff000c0cf033303cd
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 758335277
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30fcb03ec3f8fcc03c4ff000c0cf033303fd
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 758343277
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc7c3df0c4fccff300f13330ff0ffc3cf000c0cf00fc03cc
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcfcfec3f8cfe0ff83f2c0f8ffdf3f43fdfff40fe
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 758351277
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10f30fcc03c4ff000c0cf00fc0ccc
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe3ffb0fe0fcb03e03f8cfe
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 758375277
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83f3c0f83fd0fcb0fe03c4ccc3f303f000c0cf03fc03f1
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 758383277
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf03e0ff43f2c3f8fcc03c4ff000c0cf033303f1
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 758391277
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30fcb03ec3f8fcc03c4ff000c0cf033303fd
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 758399277
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30fcb03ec3f8fcc03c4ff000c0cf033303fd
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 761447277
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf0fe0fcb03e0ff8cf10fc4fcc00c0ccc03c4ff1
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 8444647277
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cfc3fb03eccfb3fe0fc80f133c8ccc00c03303f30ff2
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 9724647277
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcff83f3ccf8ff2c0fb0fe33c80f103c8fcc00c0ccc0cc43f2
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 21244647277
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ffc3f8ff2c0fb3fe33c80f10fc4ccc00c03f03f303f2
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 22524647277
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fff0fe3fcb03ecff83f133c8fcc00c0ccc03c43f2
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 1987055297
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80cdc3340f13f33fccc3c43cc3333ccc033003030c000cc3333cc
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcc0333fcbff20fcc00f
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 1987063297
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3333ccc0f300cc00c0c3000330cc
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80cdc3370f1ff3003103c400d
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcfff20fcb3f23fc8033
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf003f00f033c3cf
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 1987079297
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80cdc3340f13f33fccc3c43cc3333ccc033003030c000cc3333cc
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcc0333fcbff20fcc00f
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 1987095297
noncomputable def c1075tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b4859b66a84d2166d9aa314859b66a882a601d9aa314800766a8ed2001d9aa26a980766a8001201968720a9800050c9aa600014326a48000180000000006020a480001804d20000143134800766a8
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa414000ec955350003b25003b66ee8f26a9d9b6534003166ee8f00000003281ed2166d94d26a98076534c52166d94d3b4800765349aa766d9aa3148007653482a601d94d20a9d9b6534
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244617135784) c1075tll c1075tlr
noncomputable def c1075trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15350000483003b66edf4a9050000483001366edf4953536cdb4d00000194e0800c59bb7d254d43b36d341da36cddc1a4143b36d3409a36cddc106283b377041da0ecddc10628db3770690536cdb4d
noncomputable def c1075trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x768db361bc000376fc7707683b361bc000376fee306283b361bc18a36cd86fa414db3676e9050ecd9db54d43b3676e90500039db0268000e05c000376fc2754d4000e76d53536cd9db
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13268099) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41354583489) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb37766d803b36cd1d9a01940018000), (unpackWindows 14 3 5 0xe801807680c5009a4d5382a7da43148269054d548280048000), c1075t⟩
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tll.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlr.values = true := by
  decide +kernel
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244617135784) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trl.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trr.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13268099) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41354583489) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 1987103297
noncomputable def c1076tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x236230037d8440002400c5607096230037d8447188c00df6110961400000a0c0000000000c0142890000030050a3000000c02361400000a0c
noncomputable def c1076tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c7130da3d8844d85000035da002530da3d88425c4c368f621188dc0d77d84425c7035df6111c71c0d77d8448dc7035df6111c6140000ca5c
noncomputable def c1076tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2594386204740) c1076tlll c1076tllr
noncomputable def c1076tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c4d80035df518d85000da3ca5850a0000df312536000d77d44961400368f296234c368f621000000000c5016142800036895c61400368f29
noncomputable def c1076tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x188d80da3e15225c60368f8549c7180da3e1528dc60368f854a36140037d12a0000000c51c0896140037d12a7185000df44a802580da3e152
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 621052274532177) c1076tlrl c1076tlrr
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 623504926169220) c1076tll c1076tlr
noncomputable def c1076trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x94d80036943f000003147240d850a00000c0f009600003505d88d30d77d16225c4c35df4589c7130d77d1628dc4c35df4589850a00000903
noncomputable def c1076trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c6235df45c4f8dc7177d1713d88dc5df45c4f2588d77d1713c971c5df45c4f8d36000da50fc00095df45c4f0097177d1713dc71c5df45c4f
noncomputable def c1076trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 497906972267583) c1076trll c1076trlr
noncomputable def c1076trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c71c68f8536300025a3e14d8c025c68f8536325c71a3e14d8e37180df463530096037d18d4c97180df4635371c6037d18d4d88d80df46353
noncomputable def c1076trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x8dc6000d751fc97180035d47f71c6000d751fe362368f8536362371a3e14d8c962368f853637188da3e14d8d88d80000d47f
noncomputable def c1076trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 623545113138019) c1076trrl c1076trrr
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 622475481472079) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2555731497314) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xd77c00df0036800d70da3c00c50000c0000), (unpackWindows 27 3 6 0x236237188c962362372371c71c70971c0097188d88dc61c71825c6234d87136094d80096236147185096146234e371371c4c97130094d850a000240000), c1076t⟩
theorem c1076tlll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlll.values = true := by
  decide +kernel
theorem c1076tllr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tllr.values = true := by
  decide +kernel
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2594386204740) c1076tlll c1076tllr (by decide +kernel) c1076tlll_closed c1076tllr_closed
theorem c1076tlrl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlrl.values = true := by
  decide +kernel
theorem c1076tlrr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlrr.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 621052274532177) c1076tlrl c1076tlrr (by decide +kernel) c1076tlrl_closed c1076tlrr_closed
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 623504926169220) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trll.values = true := by
  decide +kernel
theorem c1076trlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trlr.values = true := by
  decide +kernel
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 497906972267583) c1076trll c1076trlr (by decide +kernel) c1076trll_closed c1076trlr_closed
theorem c1076trrl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trrl.values = true := by
  decide +kernel
theorem c1076trrr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trrr.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 623545113138019) c1076trrl c1076trrr (by decide +kernel) c1076trrl_closed c1076trrr_closed
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 622475481472079) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2555731497314) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1987111297
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c30ff033c03f03cc003030c033003c000c
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cdcfc70f10fc40cdff333cc3f33cccc330ccc0f300f1
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3cccf0330ccc0f3ffcb3f23fcbf32ccc8f320fc8033
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfcc3f00f0c3fff3cfccff3003c0cf
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1079M : Machine 4 := unpackMachine4 1987135297
noncomputable def c1079tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc3330c0c00c0c3000300cc
noncomputable def c1079tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fdc3f40f1cf30fccff330f1
noncomputable def c1079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1079tll c1079tlr
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cfc03c0cf0f3fff3cfccff3c0ccff2ffc80330fcc00f
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079tll_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tll.values = true := by
  decide +kernel
theorem c1079tlr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tlr.values = true := by
  decide +kernel
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1079tll c1079tlr (by decide +kernel) c1079tll_closed c1079tlr_closed
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 1987175297
noncomputable def c1080tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc52001ddaa00048065a1c4d2001ddaa1348000050c000000006020a48000180929200006020a9000050c
noncomputable def c1080tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b76ee8f314c5dbba3ced3176ee8f000c5dbba3c82a401ddaa31480077534ed2001dd4d134c5dbba3c
noncomputable def c1080tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4073776969384) c1080tlll c1080tllr
noncomputable def c1080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1376edf4b1485dbb7aaed2176edea80000065382a7683bb77069050eeddc94d2176edeaa98a0eeddc102683bb770418a0eeddc1a414000ee9714eddbba3ced3b76ee8f000000032815494000ee941da0eeddc1
noncomputable def c1080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326840527420) c1080tll c1080tlr
noncomputable def c1080trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa414000120f14eddbb7d2ed3b76edf4800eddbb7d24d3176edf4b14c5dbb7d2ed3176edf4934eddbb7d2
noncomputable def c1080trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa768ddbfb0e98a376fec30768ddbfb0c09a376fec30000329d20c09a00038170000ddbf09c18a376fec3
noncomputable def c1080trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453041124483) c1080trll c1080trlr
noncomputable def c1080trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa768ddbf1de98a376fc770768ddbf1dc09a376fc77a7683bb61bc000376fc770628ddbf1de98a0eed86fa768ddbfb8c18a0eed86fa628ddbfb8c000376fee30268ddbfb8c18a376fee30768ddbfb8c1da0eed86f
noncomputable def c1080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818840738143) c1080trl c1080trr
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3319510994) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edd80771dda01940018000), (unpackWindows 21 3 5 0x769dc53a9a7400ef698c5309a6000c53b407694c5018a013482a5da431482690549548280048000), c1080t⟩
theorem c1080tlll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tlll.values = true := by
  decide +kernel
theorem c1080tllr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tllr.values = true := by
  decide +kernel
theorem c1080tll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4073776969384) c1080tlll c1080tllr (by decide +kernel) c1080tlll_closed c1080tllr_closed
theorem c1080tlr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tlr.values = true := by
  decide +kernel
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326840527420) c1080tll c1080tlr (by decide +kernel) c1080tll_closed c1080tlr_closed
theorem c1080trll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trll.values = true := by
  decide +kernel
theorem c1080trlr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trlr.values = true := by
  decide +kernel
theorem c1080trl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453041124483) c1080trll c1080trlr (by decide +kernel) c1080trll_closed c1080trlr_closed
theorem c1080trr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trr.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818840738143) c1080trl c1080trr (by decide +kernel) c1080trl_closed c1080trr_closed
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3319510994) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 1987183297
noncomputable def c1081tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3300cc00f33000c000c030300003000cc
noncomputable def c1081tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f300fccc3f30f3ccf0f3033ccccf33f3cc
noncomputable def c1081tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1081tlll c1081tllr
noncomputable def c1081tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcb00fdf0fc400fd00fcb03f1c03c403f1fff303fcccff30ffcc003c4c3f1
noncomputable def c1081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c1081tll c1081tlr
noncomputable def c1081trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcc00333ffcbfff20ffcb0ff233fcbcff2cffc80ff3
noncomputable def c1081trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3f3fcf3ff3fcfcfc3f3ccfcf0ff3fc3cfc0f3cc3cff033c00cfc033cc0cf00f3c0fcf
noncomputable def c1081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1081trl c1081trr
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1081t⟩
theorem c1081tlll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlll.values = true := by
  decide +kernel
theorem c1081tllr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tllr.values = true := by
  decide +kernel
theorem c1081tll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1081tlll c1081tllr (by decide +kernel) c1081tlll_closed c1081tllr_closed
theorem c1081tlr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlr.values = true := by
  decide +kernel
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c1081tll c1081tlr (by decide +kernel) c1081tll_closed c1081tlr_closed
theorem c1081trl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trl.values = true := by
  decide +kernel
theorem c1081trr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trr.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1081trl c1081trr (by decide +kernel) c1081trl_closed c1081trr_closed
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 1987191297
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80fdc3f40f13f33fccc3c43cc3333ccc033003030c000cc3333cc
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcc0333fcbff20fcc00f
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 1987199297
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80fdc3f40f13f33fccc3c43cc3333ccc033003030c000cc3333cc
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcc0333fcbff20fcc00f
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 3267055297
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c0c300030ccc
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83cdcf340cd03c70f100370cd
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcfff20fcb3f23fc8033
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf003f00f033c3cf
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 3267111297
noncomputable def c1085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x331ff30031f333f0c3330fccf030ff03030f3000c0c3033c0f0c
noncomputable def c1085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c83cdcf37032033430dcc3400dc3c43f1c0370cd
noncomputable def c1085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1085tll c1085tlr
noncomputable def c1085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf3cccfff2c0cc0f3cfcb0f20fcbf32ccc8f3203c8ff2
noncomputable def c1085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033f00fcc3cff30fcf3f3ffcf0cf
noncomputable def c1085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1085trl c1085trr
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1085t⟩
theorem c1085tll_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tll.values = true := by
  decide +kernel
theorem c1085tlr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tlr.values = true := by
  decide +kernel
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1085tll c1085tlr (by decide +kernel) c1085tll_closed c1085tlr_closed
theorem c1085trl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trl.values = true := by
  decide +kernel
theorem c1085trr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trr.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1085trl c1085trr (by decide +kernel) c1085trl_closed c1085trr_closed
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 3267151297
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fc83032000f7003d00fcbf3cc003c733cc000c033cc3cf3300f1
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cffffcc00cfc033c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 3267183297
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fd00ff40ff133fc7003d003c4c0f1000c033cc0ff30c3f1
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3c0ff33033cc3cf0cfc80ff203ff70ffd00fc83ff2
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 3267191297
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff40f2c3f403d03f43fd03c7fcc00c7ccc00c0ccc3f330f1
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3f00fc33f3cf3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 4550247297
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcb00f100fcb03f23cf33f3cc000c033ccccf3000f1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cfff3fffccc0cff3fcc3ff303fcf0ff333fcf3ff3
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 4566247297
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333c0ff33033f0f0ec003b0c0e00f380cf1003c430f103cc00030300c0cc300cf3003f2
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 4588647297
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f2000fb03f20c0c803f230fcbf3cc003c733cc000c033cc3cf3300f1
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cffffcc00cfc033c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 4598247297
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc43fcc003c433f103fc0cff0000c0c0f030fc033cc
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c0ff33033cc3cfc0ff80ffe03fcb003ec03fb0ffe
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 4601447297
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f203fc80ff133fc403f2003c4c0f1000c033cc0ff30c3f1
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3c0ff33033cc3cfc0ff80ffec00fb00fe00ffb0ffe
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 5827095297
noncomputable def c1094tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1529568f68f280002400c55871529500368f2848c5400da3ca1529500000a0c0000000000c0152890000030048c2400000c01231500000a0c
noncomputable def c1094tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x48c5400da28f1c61268f69f3054a5400da28f0959268f69f302564800da7cc2559200369f307184800da7cc2559268f69f30
noncomputable def c1094tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320049838985000) c1094tlll c1094tllr
noncomputable def c1094tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x9560da7e1495923000036895848c0000da2500958369f8524a54a0000da2548c55a3da28f0002569f8568c0000000031404c54a0000da25
noncomputable def c1094tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x29528f68f6955648c0da3da5561230368f6954a54a0da3da5500958f69f852409563da7e14901c60f69f8524c54a0da3da55
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7799889715529) c1094tlrl c1094tlrr
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372276641303100) c1094tll c1094tlr
noncomputable def c1094trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1648c0000090300071a7e18d88a54a00000903315280000240c000969f8515a59230f68f6955848c3da3da550000000c51c08002569f8515a
noncomputable def c1094trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61230000355acc54a0000d56b59230000355ac001c69f85847256480000303c02560000d21700001f851709ca54a0000d56b
noncomputable def c1094trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 206686467) c1094trll c1094trlr
noncomputable def c1094trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1f86395cd648c3da3d56b61230f68f55aca54a3da3d56b31528368f55ad648c0da3d56b61230368f55acc54a3da3d56b
noncomputable def c1094trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1f851725c09563da7d28701c60f69f4a1c09560da7d2877184800da31fe559268f68c7f71849a3da31fc07180da7d287
noncomputable def c1094trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 657035510582399) c1094trrl c1094trrr
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 181737475003755) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 216922652400213) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x69f84f69f0da7da3da00368f68f0da3c00c50000c0000), (unpackWindows 16 3 6 0x94001c01c60095600959231554a55c61295648959261231648c31528a54a000240000), c1094t⟩
theorem c1094tlll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlll.values = true := by
  decide +kernel
theorem c1094tllr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tllr.values = true := by
  decide +kernel
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320049838985000) c1094tlll c1094tllr (by decide +kernel) c1094tlll_closed c1094tllr_closed
theorem c1094tlrl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlrl.values = true := by
  decide +kernel
theorem c1094tlrr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlrr.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7799889715529) c1094tlrl c1094tlrr (by decide +kernel) c1094tlrl_closed c1094tlrr_closed
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372276641303100) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trll.values = true := by
  decide +kernel
theorem c1094trlr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trlr.values = true := by
  decide +kernel
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 206686467) c1094trll c1094trlr (by decide +kernel) c1094trll_closed c1094trlr_closed
theorem c1094trrl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trrl.values = true := by
  decide +kernel
theorem c1094trrr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trrr.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 657035510582399) c1094trrl c1094trrr (by decide +kernel) c1094trrl_closed c1094trrr_closed
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 181737475003755) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 216922652400213) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 5827111297
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3c33f0c3330ff03030f3000c0c3033c3c0c
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2ccc8f32fcc83cdcf340cd03c70f1c334332
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff333cfcf30fcf33303cf033ffc80330ccf0f3
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c30f003f00fcc3cccf
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 5827175297
noncomputable def c1096tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2528576dd49f1850e0035db2838a4000d76ca000215db7527c0002400c54870948e0035db280000000000c00e2890000030040a2400000c02148e0035db28
noncomputable def c1096tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x148520d76dd390094835db74e408520d76dd394a14835db74e5438a0000d7256148576dd49f000000000c50148e2800035c94a40a0000d725
noncomputable def c1096tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 585633248006780) c1096tlll c1096tllr
noncomputable def c1096tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8576dd352a148e5db75f2a6143976dd7ca800095db74d4a50e2835db75040000003147024985035db74e546140d76dd3948e2835db7504948e5db75f2a
noncomputable def c1096tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc51c9036146176dd7d49238a00000903290280000240c94985db75f528528576dd352985215db74d4a0006176dd7d4a14985db75f52
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 163420782939466) c1096tlrl c1096tlrr
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6683195006265) c1096tll c1096tlr
noncomputable def c1096trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4a149b75f84ed85185db7543700949b75f84ec08526dd7e13b0006176dd50dc94985db7543738a400000283c02520000ce1700001b74d609e14985db75437
noncomputable def c1096trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x128526dd7e16300001b75f858c02526dd7e16302149b75f858d238a0000d05f01851b75f84ed26146dd7e13b51851b75f84ed438a0000d05f
noncomputable def c1096trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 360993844093243) c1096trll c1096trlr
noncomputable def c1096trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x6140d76ce770214835db39dd28520d76ce775214835db39de148e0035ca6f01851b75f858d26146dd7e16351851b75f858d850e0035ca6f
noncomputable def c1096trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x146146dd3588752149b74d621c06146dd3588749851b74d621c08526dd358875185035db39dc00006dd3588700949b74d621d28526dd35887
noncomputable def c1096trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 323342543801975) c1096trrl c1096trrr
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 360993844093283) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 163337606269455) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x5db7435db0035c00c50000c0000), (unpackWindows 24 3 6 0x6148614a12528400216146214982526000185185126140185148524a148085200948e2906143a148e25238a40a50e29238a000240000), c1096t⟩
theorem c1096tlll_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlll.values = true := by
  decide +kernel
theorem c1096tllr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tllr.values = true := by
  decide +kernel
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 585633248006780) c1096tlll c1096tllr (by decide +kernel) c1096tlll_closed c1096tllr_closed
theorem c1096tlrl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlrl.values = true := by
  decide +kernel
theorem c1096tlrr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlrr.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 163420782939466) c1096tlrl c1096tlrr (by decide +kernel) c1096tlrl_closed c1096tlrr_closed
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6683195006265) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trll_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trll.values = true := by
  decide +kernel
theorem c1096trlr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trlr.values = true := by
  decide +kernel
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 360993844093243) c1096trll c1096trlr (by decide +kernel) c1096trll_closed c1096trlr_closed
theorem c1096trrl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trrl.values = true := by
  decide +kernel
theorem c1096trrr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trrr.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 323342543801975) c1096trrl c1096trrr (by decide +kernel) c1096trrl_closed c1096trrr_closed
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 360993844093283) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 163337606269455) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 5827183297
noncomputable def c1097tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc703f1003c4ffccfff3300f10ff30f3ccfcf3033cc000c03030ccf333fcc
noncomputable def c1097tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff2cffc8cff203fcb0ff2f3fcb03f230fcb00fdf0fc400fd00fcbc3f2
noncomputable def c1097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1097tll c1097tlr
noncomputable def c1097trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f00cf0003cfff3fffcf000f0ffcccff3f3fcc0ff3fffc80033c3fcf3ff3
noncomputable def c1097trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c3fcf33f3fcfcfcff3fc3cf03f3f03cff033c03cf30f3f0fcf
noncomputable def c1097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c1097trl c1097trr
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1097t⟩
theorem c1097tll_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tll.values = true := by
  decide +kernel
theorem c1097tlr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tlr.values = true := by
  decide +kernel
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1097tll c1097tlr (by decide +kernel) c1097tll_closed c1097tlr_closed
theorem c1097trl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097trl.values = true := by
  decide +kernel
theorem c1097trr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097trr.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c1097trl c1097trr (by decide +kernel) c1097trl_closed c1097trr_closed
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 5827191297
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcb0fdc3c40fd0fc8fccff30ccc00c0c30f3300f1
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3fff3003f3f300cc3f33fcf00f
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 8387055297
noncomputable def c1099tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c3ccc0000cc00303330000c03030cc0c33330
noncomputable def c1099tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd003c700f10033733ccc0c30c30c0cf30f3cc
noncomputable def c1099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c1099tll c1099tlr
noncomputable def c1099trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300fcb03f230fc83ccd033370ccd333373ccd
noncomputable def c1099trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cf0ffcf3ff33033f0ff3003cf00f303fcccff3
noncomputable def c1099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1099trl c1099trr
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1099t⟩
theorem c1099tll_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tll.values = true := by
  decide +kernel
theorem c1099tlr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tlr.values = true := by
  decide +kernel
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c1099tll c1099tlr (by decide +kernel) c1099tll_closed c1099tlr_closed
theorem c1099trl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099trl.values = true := by
  decide +kernel
theorem c1099trr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099trr.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1099trl c1099trr (by decide +kernel) c1099trl_closed c1099trr_closed
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 8387063297
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c433103c4ccc00c0c303cc0fcc
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3f20c340cd03c83f3
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 8387079297
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03c3f3003c30f0334fcc03c4f3000c0c3033303f2
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 8387095297
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c3f20fcf30f03c4ccc3f3033000c0c303cc00cd
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 8387103297
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc0f20fcb00f03c4fcc0cc4f3000c0c3033300cd
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 8387111297
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd0333400f1ccc3033cc033c73330cc0300330000c330300ccc0330c
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf333cc0ff33033cc033303cf333200cc8333200fc80cf3
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 8387119297
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30cf000c0c303cc0ff0
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3f30f343f20ccf00f
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 8387135297
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30330cccc333330000c330300ccc3300c
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033cc0f303fcc03f2303f40cfd333f4c033
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 8387159297
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0c030330c0c30030000cc0030300c0c3c333303ccc33030000c030300ccc330f0
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f70cfdc03f700f1003f4c0fd3cf3033ccccf33030ccf030030c30c3000f1
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3c0cccc333300cc0033c00cc0333c0fc8c3fd00fc803fd0f3f73cfdc0ff4c3f2
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cf3033f330f3cc3fc0cfcc03f3ff30c03ccff303fcf0ff30ffcc330f
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 8387175297
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc0fd0fcb00f03c4ccc3f30f3000c0c300fc03f1
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 8387183297
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c3f20fcf30f0fc4fcc03c4f3000c0c3033300fd
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 8387191297
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fc83f3cc3cfcc03c4f3000c0c3033300fd
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 8387199297
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fc83f3cc3cfcc03c4f3000c0c3033300fd
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 9679847297
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f3103c403100c0ccc3f30c31
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f03383f3003c30f
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 9686247297
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0ce0fcf30f03c4c313cc4ccc00c03303f303f2
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 9689447297
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc3f2033b00f03c43313cc4fcc00c0ccc30c40f2
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 9718247297
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc3f203fb00f03c4c313cc4ccc00c03f03f303f1
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 9721447297
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0fe0fcf30f0fc4f3103c4fcc00c0ccc30c43f2
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 9724647297
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f03f83f3cc3cf3103c4fcc00c0ccc30c43f2
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 9727847297
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f03f83f3cc3cf3103c4fcc00c0ccc30c43f2
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 10947055297
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32815494000e494004806581c0012e6d207130b806e83492a40001432ea9000050c000000006024a48000180ba920000602f0b800050c
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21780003bbb02603736f4c00036874830260000dc5c0000dcda275494000120e175000048300000194e0800039b4382001201b9b080000ca7483
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2299149695269) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1cda006e1b9a01940018000), (unpackWindows 10 3 5 0x2f0ba617baa5254a178013085d4a9280048000), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2299149695269) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 10947063297
noncomputable def c1120tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b6ee9fab3cedbb07eacf136ee9fab3cedba01c2cf3b6e8010b3c4dba01c2cf136ec1fab3c0013a7eac700048065b1c001307eac73b6e800018000000000603aa48000180edba000143136e8010b3c
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xedbb07e9eabaac00059b20001a7e8e080000065382000107e8e0936ec1fa7aab754000f097aac000060dedb00001836d860000281edaa0016d3158600002810000000ca06ddb0003c75
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4031497919308) c1120tll c1120tlr
noncomputable def c1120trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xe0fd27b56c000205c09b00038170000fd1d20edd500004830000329d20d55b00008174dbba7e9f6bb6ec1fa7da0013a7e9f6800480707daeaaa0041f6bb6a80107da4dbb07e9f6bb6ee9fa7da
noncomputable def c1120trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x26cfd3f5deddb3f4fd77026cfd3fbac09b0e0feebb76c383fbaeddb3f4feeb026c083fbaedd500b3ae3b76c02ceb8edd5020fd57b76c0003b0eddb0003ec3b76c083f55eddb020feeb
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66387239) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4083440179634) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a7ea0fd00700020fd3c707820f00ca00140018000), (unpackWindows 11 3 5 0x1db7536ef6d8eab16ed809b76d5eaab6ea80048000), c1120t⟩
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tll.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlr.values = true := by
  decide +kernel
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4031497919308) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trl.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trr.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66387239) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4083440179634) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 10947079297
noncomputable def c1121tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b18800cb54001327eac7136e8072b3c8c620032d53b6e800050c00000000603aa480001808dba00006000048065b1c
noncomputable def c1121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb7540032b8800049fa382001201c9f6bb1b0003c750000000ca06dd50003c258c6c000f1d40000065382
noncomputable def c1121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3150492781396) c1121tll c1121tlr
noncomputable def c1121trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x393f49e36c000060f026c000e45c0003f47483ec6c0032b8add500004830000329d20faac000060f
noncomputable def c1121trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26c393fbafb1881958dbb762065636eddb0003ecbedba06562ae31b0000eb3ec6c0003ace31881958db
noncomputable def c1121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1335333836971) c1121trl c1121trr
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412429495010) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x127e80390e4f001801940018000), (unpackWindows 12 3 5 0xedba9b76ddb76368c6c04dadd8f6318c636ea80048000), c1121t⟩
theorem c1121tll_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tll.values = true := by
  decide +kernel
theorem c1121tlr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tlr.values = true := by
  decide +kernel
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3150492781396) c1121tll c1121tlr (by decide +kernel) c1121tll_closed c1121tlr_closed
theorem c1121trl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121trl.values = true := by
  decide +kernel
theorem c1121trr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121trr.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1335333836971) c1121trl c1121trr (by decide +kernel) c1121trl_closed c1121trr_closed
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412429495010) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 10947095297
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd0333400f1ccc3033cc033c73330cc0300330000c330300ccc0330c
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf333cc0ff33033cc033303cf333200cc8333200fc80cf3
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 10947111297
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc800f13033403320cc33330c000c33030cc03033cc
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf03fccc0cf0333c0cf300fc8c033303ccccf3
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 10947119297
noncomputable def c1124tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0cc3c0f0f0cf3c33330000c33030cf0c33f30
noncomputable def c1124tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc303c0ccf030300c3cfc33ff03ffc3300c
noncomputable def c1124tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1124tlll c1124tllr
noncomputable def c1124tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3333cc0ff333ccc0fc333f0ccc33033cc
noncomputable def c1124tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff34cfcd0ff3433cd30334cccd30f3733cd
noncomputable def c1124tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1124tlrl c1124tlrr
noncomputable def c1124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1124tll c1124tlr
noncomputable def c1124trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f320cccb33320fccb3c32cc0c80c320f0c80332
noncomputable def c1124trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccccf330fccc3333300cccc3330ccf3333
noncomputable def c1124trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1124trll c1124trlr
noncomputable def c1124trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303ccff33003cc3f3303cc0cf3333cc0ff3
noncomputable def c1124trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3ccccf30f3cc0cf03c3ccf0f0033c0ccf
noncomputable def c1124trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c1124trrl c1124trrr
noncomputable def c1124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1124trl c1124trr
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1124t⟩
theorem c1124tlll_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlll.values = true := by
  decide +kernel
theorem c1124tllr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tllr.values = true := by
  decide +kernel
theorem c1124tll_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1124tlll c1124tllr (by decide +kernel) c1124tlll_closed c1124tllr_closed
theorem c1124tlrl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlrl.values = true := by
  decide +kernel
theorem c1124tlrr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlrr.values = true := by
  decide +kernel
theorem c1124tlr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1124tlrl c1124tlrr (by decide +kernel) c1124tlrl_closed c1124tlrr_closed
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1124tll c1124tlr (by decide +kernel) c1124tll_closed c1124tlr_closed
theorem c1124trll_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trll.values = true := by
  decide +kernel
theorem c1124trlr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trlr.values = true := by
  decide +kernel
theorem c1124trl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1124trll c1124trlr (by decide +kernel) c1124trll_closed c1124trlr_closed
theorem c1124trrl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trrl.values = true := by
  decide +kernel
theorem c1124trrr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trrr.values = true := by
  decide +kernel
theorem c1124trr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c1124trrl c1124trrr (by decide +kernel) c1124trrl_closed c1124trrr_closed
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1124trl c1124trr (by decide +kernel) c1124trl_closed c1124trr_closed
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 10947135297
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc800f1303f403320cc33330c000c33030cc03033cc
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf03fccc0cf0333c0cf300fc8c033303ccccf3
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1126M : Machine 4 := unpackMachine4 10947175297
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330ccc0333c0c0ffc333f003fc33ff0cf3c33f30cc3c33c30000c33030cccc033f0
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffd30ff40ffd303f400f103fc4ccfd0ff3033ccccf3330cc0fc333f0ccf3333fcc
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1126tll c1126tlr
noncomputable def c1126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f330ccccf33300cc03f203fc8cc330fcc83332ccccb3c32cc0c83c3200ccb3f32
noncomputable def c1126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c00cf3033ccccf30c3cc00f3303c0ff3333ccc3f333fcccf0f
noncomputable def c1126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1126trl c1126trr
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126trl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trl.values = true := by
  decide +kernel
theorem c1126trr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trr.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1126trl c1126trr (by decide +kernel) c1126trl_closed c1126trr_closed
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 10947191297
noncomputable def c1127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0cccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3320f0cb3c320c0c8c3fd33ff73032303f73fcc003c733cccf33033cc0ff30ccfd
noncomputable def c1127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1127tll c1127tlr
noncomputable def c1127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf333cccc0f3330cf3ff2300ccc333ccfc803f20cfc83f32cccc80f32cfcc83ff2
noncomputable def c1127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf3333cc0cf0333cc3cf33c3ccc0f30c3ccff330fcc0ff33003c00cf
noncomputable def c1127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1127trl c1127trr
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1127t⟩
theorem c1127tll_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tll.values = true := by
  decide +kernel
theorem c1127tlr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tlr.values = true := by
  decide +kernel
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1127tll c1127tlr (by decide +kernel) c1127tll_closed c1127tlr_closed
theorem c1127trl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trl.values = true := by
  decide +kernel
theorem c1127trr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trr.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1127trl c1127trr (by decide +kernel) c1127trl_closed c1127trr_closed
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 12227095297
noncomputable def c1128tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xf85e7090000978f45a1c00000385e7090000900315a1c0000000000c0192890000030064a6400002830000978f15a1c
noncomputable def c1128tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71955e3de84c1c655000021307195400de84c0071978f78f2801c6400de3ca1c71900378f2864a65e3de3ca1c71978f78f28
noncomputable def c1128tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 442660808003368) c1128tllll c1128tlllr
noncomputable def c1128tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x71554f78f856002553de3e15801554f78f856005550de3e158009540003856002550de3e15871554378f8560071c3e179c5400000f85e7150001c3e179c5401c55e3d16931929978f78a3c00025e3d16930001578f45a4c71c55e3d16931c71c3e179c54
noncomputable def c1128tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 442660808002108) c1128tlll c1128tllr
noncomputable def c1128tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x71c6400de2a1007193de3ca8471c64f78f2a1007190de3ca8471c6400002a1007190000ca8471c64378f2a10071c78f78f7000001e3de3dc0001c78f78f7001c71e85e7190071c02179c6471c70085e7190001c7a179c6471c71e85e7191c71c78f78f70
noncomputable def c1128tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x29928378f799407193de85e5571c64f7a1795407190de85e5501c55e3e17955c71578f85e5571c6437a17954000978f85e5571c6400217954000900385e55719280003789400000000c50100000f78f1404a64a0000de2501c6400217954001578f85e55
noncomputable def c1128tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500387194309252) c1128tlrl c1128tlrr
noncomputable def c1128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 120294186084) c1128tll c1128tlr
noncomputable def c1128trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71c70f78f7994001c3de3de6501c70f78f7994a64a3de3de6500070378f7994071c0de3de6571c70378f7995c64a3de3de65
noncomputable def c1128trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71e3d14dc8000078f4470200001e3d14dc800000031470200070f78f45c4071c3de3d17171c70f78f45c4000078f14702
noncomputable def c1128trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1038340465) c1128trlll c1128trllr
noncomputable def c1128trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1c64f78c54ac07190de3152b71c64378c54ac07190003152b00968378f585c025a3de3d61771c64000c54adc64a00000c0f00000f447240c00003d14c903000003147240dc71c78f45372299280000240dc64a0000090300000f147240c025a0000d617
noncomputable def c1128trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7818869756786) c1128trll c1128trlr
noncomputable def c1128trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1c70f45355cc00003d14d57300070f45355cc071578f5956b00025e3d655ac001578f5956b71c55e3d655adc55a3de3d64700968f78f591c055a3de3d64701568378f591dc64a00378c3f71929e3de30fc025a0de3d64771568378f591c00090035956b
noncomputable def c1128trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x71c70f7a165edc71c0de8597b01c70f7a165edc71c78f8597b00071e3e165ec071c78f8597b01c7037a165edc71c0008597b71928f78f65ec071c0008597b71928378f65eca64a0000d97b71928000365eca64a0de3d97b29928f78f65ec001c0038597b
noncomputable def c1128trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500399074497907) c1128trrl c1128trrr
noncomputable def c1128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500386203112747) c1128trl c1128trr
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 499496339627621) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x3de8437a178f8400e100085e3de00379e3d13de3c378f78f1400c50000c0000), (unpackWindows 13 3 6 0x1c71c01c70001c71c64071964a65c71501c54001571928a64a000240000), c1128t⟩
theorem c1128tllll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tllll.values = true := by
  decide +kernel
theorem c1128tlllr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlllr.values = true := by
  decide +kernel
theorem c1128tlll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 442660808003368) c1128tllll c1128tlllr (by decide +kernel) c1128tllll_closed c1128tlllr_closed
theorem c1128tllr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tllr.values = true := by
  decide +kernel
theorem c1128tll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 442660808002108) c1128tlll c1128tllr (by decide +kernel) c1128tlll_closed c1128tllr_closed
theorem c1128tlrl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlrl.values = true := by
  decide +kernel
theorem c1128tlrr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlrr.values = true := by
  decide +kernel
theorem c1128tlr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500387194309252) c1128tlrl c1128tlrr (by decide +kernel) c1128tlrl_closed c1128tlrr_closed
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 120294186084) c1128tll c1128tlr (by decide +kernel) c1128tll_closed c1128tlr_closed
theorem c1128trlll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trlll.values = true := by
  decide +kernel
theorem c1128trllr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trllr.values = true := by
  decide +kernel
theorem c1128trll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1038340465) c1128trlll c1128trllr (by decide +kernel) c1128trlll_closed c1128trllr_closed
theorem c1128trlr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trlr.values = true := by
  decide +kernel
theorem c1128trl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7818869756786) c1128trll c1128trlr (by decide +kernel) c1128trll_closed c1128trlr_closed
theorem c1128trrl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trrl.values = true := by
  decide +kernel
theorem c1128trrr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trrr.values = true := by
  decide +kernel
theorem c1128trr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500399074497907) c1128trrl c1128trrr (by decide +kernel) c1128trrl_closed c1128trrr_closed
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500386203112747) c1128trl c1128trr (by decide +kernel) c1128trl_closed c1128trr_closed
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 499496339627621) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 12227103297
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34fcc00c40f1f3c3ff000c3c30fcc0ccc
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf30ccf333f340f20fc83f3
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 12227175297
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f133303cc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33c3333ccc3f20ff4ffd30cc3f3
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 12227183297
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3f300f10fc7ff000c3c30f3c0ccc
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cf333ff43f230cc3f3
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 14787095297
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c7330c0cf3000f10ccc33330000c3303000cc3300c
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccff333cc0ff3303fcc03303334cccd00fc8c0f3
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 14787111297
noncomputable def c1133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c1133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb3cd0ccb33203370cdff300f1c3c43cd
noncomputable def c1133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1133tll c1133tlr
noncomputable def c1133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf3c0cf333cfc8ff2ffc80f3
noncomputable def c1133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffffcf03fccfccff
noncomputable def c1133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1133trl c1133trr
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1133t⟩
theorem c1133tll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tll.values = true := by
  decide +kernel
theorem c1133tlr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlr.values = true := by
  decide +kernel
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1133tll c1133tlr (by decide +kernel) c1133tll_closed c1133tlr_closed
theorem c1133trl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trl.values = true := by
  decide +kernel
theorem c1133trr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trr.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1133trl c1133trr (by decide +kernel) c1133trl_closed c1133trr_closed
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 14787175297
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcccff3033cccc03330ccccf300ff00ffc033f0000c33030ccfc33ff0
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff03fccc03f303fc03f203fc80ffd03fc4c0fd33ff4c033
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 14787191297
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80fd03c70f1c3f7ccc3f30c0c00c0c303333fcc
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc3fc3ffcffcff3ffcc3f3ffcb033cfcf03f
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 16067135297
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f433cc003c7300c000c330303c0c0f00c
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303ffc03303fcc03f2f03f430fdcc3f4c033
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 16067151297
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ffcc3fcf0ff303fc03f203fcc30ff3c0c8f03dfc0f400f1000c033cccc0f7f032
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 16067199297
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xc0ff00fc80ff3003c400300cf33303d
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 17350247297
noncomputable def c1139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1ccf30f3ccfcf3300cc000c0c0300033033cc
noncomputable def c1139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038c3f2f0fc803f20c3c730f10c0cb03f2
noncomputable def c1139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1139tll c1139tlr
noncomputable def c1139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcf0ff333fcfc3ce00f3b03ce30f380ff3
noncomputable def c1139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303fc003fcffccfff3fffcc00ff
noncomputable def c1139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c1139trl c1139trr
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1139t⟩
theorem c1139tll_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tll.values = true := by
  decide +kernel
theorem c1139tlr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tlr.values = true := by
  decide +kernel
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1139tll c1139tlr (by decide +kernel) c1139tll_closed c1139tlr_closed
theorem c1139trl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139trl.values = true := by
  decide +kernel
theorem c1139trr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139trr.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c1139trl c1139trr (by decide +kernel) c1139trl_closed c1139trr_closed
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 17375847297
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f1c3c4fcc00c0cccf333fcc
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e3338ff2f3c83f2cfcbff2
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03fc0fcff3ff383f3cfcfff3
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3cfff3f03fc3ff
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13119) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13119) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 17388647297
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f8c3ef0f8ff20fcb3f2ffc8c3203c70f13f300303333cccff33c32
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffc0fcff3ffcc3f33ffbffecfcc0ff
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 17398247297
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fc8c3203c70f10fc8fcc0f333cc333003003330ccf333fcc
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0ffc0fc0ff0fffff3cfccff3fff8cfef3f8ffe0fcc03f
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 17404647297
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f80fec3fbff2cfc8ff230f8c3203c70f13f300303333cccff303f2
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ff03f03fc3ff3fcc3f3cfccffe0ffb3fefffbff3
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 17407847297
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8cfe3fc83f2cfcbff2c3c7fcc03c7ccc00c0ccc3f30c32
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff03ff0ffcffcff3ffcc3f33ffbffecfcf03f
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 18627095297
noncomputable def c1145tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8b6601d9ea00048065a1c001361968726a980767a80001a7d86026a9800050c000000006026a480001808b520000602389800050c
noncomputable def c1145tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a9d9f653c9aa601d94f22d9807653c8e2601d94f13488076c349aa767d9ea22d9d9f67a88e2767d9ea1348d9f6c34
noncomputable def c1145tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2442092046248) c1145tlll c1145tllr
noncomputable def c1145tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32818b6767e94f0004d9fa7d04d2367d9f82389e9f653c8e2767d94f26a9e9f653c8b67a7d94f26a9d9fa53c
noncomputable def c1145tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31350ecfb4d0268fb3f5155350ecfb4d6cd43b3ed369168003b2554d4000ec95b350003b25c4d4000ec940003f4fb25
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65811073) c1145tlrl c1145tlrr
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394941252924) c1145tll c1145tlr
noncomputable def c1145trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15350000483a470fb3ed34000006538200016194e0b1353ecfb4da4703b3ed355353ecfb4d6cd4fb3ed36916becfb4d
noncomputable def c1145trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b3500039db0268000e25c09a3ec389754d4000e76d348d9f668fa45a000120c0000ca74834d220001a3d348e9f668f
noncomputable def c1145trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3381481440387) c1145trll c1145trlr
noncomputable def c1145trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31353ecf9dba4703b3e76d5353ecf9db6cd4fb3e76f1350ecf9dba470000e76d5350ecf9db6cd43b3e76e9168ecf9db
noncomputable def c1145trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b353ecf9eb54d43b3e7adb350ecf9eb54d4fb3e7af1353f4f9dba470fb3e76d5353f4f9db6cd4fd3e76e916bf4f9db
noncomputable def c1145trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823604206043) c1145trrl c1145trrr
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3381481454043) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823553874765) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb3f5a7dacfb00767e9efb3c767d86500cafb0c0018000), (unpackWindows 12 3 5 0xa47004d2389c5b39aa69a46916e26a6cd4a9a80048000), c1145t⟩
theorem c1145tlll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlll.values = true := by
  decide +kernel
theorem c1145tllr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tllr.values = true := by
  decide +kernel
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2442092046248) c1145tlll c1145tllr (by decide +kernel) c1145tlll_closed c1145tllr_closed
theorem c1145tlrl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlrl.values = true := by
  decide +kernel
theorem c1145tlrr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlrr.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65811073) c1145tlrl c1145tlrr (by decide +kernel) c1145tlrl_closed c1145tlrr_closed
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394941252924) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trll.values = true := by
  decide +kernel
theorem c1145trlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trlr.values = true := by
  decide +kernel
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3381481440387) c1145trll c1145trlr (by decide +kernel) c1145trll_closed c1145trlr_closed
theorem c1145trrl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trrl.values = true := by
  decide +kernel
theorem c1145trrr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trrr.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823604206043) c1145trrl c1145trrr (by decide +kernel) c1145trrl_closed c1145trrr_closed
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3381481454043) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823553874765) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 18627175297
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcbcfdc3c4cfd0fcbfcccf30fccf330030f0c0ccc0f300f1
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3f3fcfc330fcf3f3ffcc0ff
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 21187055297
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccc0f30fcc0fc0ff000c00f033c00cc
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0f343f20fcf03f
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 21187063297
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3f20f340f20fcc00d00c40f1333003033c0ff03f300cd
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 21187079297
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f0fc83f303fc3f13f300f13fc003033c03f033303cd
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 21187095297
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3f20fcf33f03c4ccc3f30cf000c03303fc03cd
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 21187103297
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcc0f20fcb03f03c4fcc0cc4ff000c0cf033303cd
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 21187111297
noncomputable def c1152tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff000fc033f0ccfc03cf0000c030f0cc3c33cf0
noncomputable def c1152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10ff333fcc003c433cc0fc3330cccf33333cc
noncomputable def c1152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1152tll c1152tlr
noncomputable def c1152trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3cfcc803f203fc80f3230f340fcd33f343f32
noncomputable def c1152trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff30ffccf3f03fcccff3300fcc0ff
noncomputable def c1152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1152trl c1152trr
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1152t⟩
theorem c1152tll_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tll.values = true := by
  decide +kernel
theorem c1152tlr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tlr.values = true := by
  decide +kernel
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1152tll c1152tlr (by decide +kernel) c1152tll_closed c1152tlr_closed
theorem c1152trl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trl.values = true := by
  decide +kernel
theorem c1152trr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trr.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1152trl c1152trr (by decide +kernel) c1152trl_closed c1152trr_closed
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 21187119297
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30fc8333c0fcfcc03c4ff000c0cf033303cd
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 21187135297
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fc83f3c0fcfcc03c4ff000c0cf033303fd
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 21187159297
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10f30fcc03c4ff000c0cf00fc0ccc
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff0fc83f3c0ff0ff
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 21187175297
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc3fd0fcb03f03c4ccc3f303f000c0cf03fc03f1
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 21187183297
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30ff43f2c0fcfcc03c4ff000c0cf033303f1
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 21187191297
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fc83f3c0fcfcc03c4ff000c0cf033303fd
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 21187199297
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fc83f3c0fcfcc03c4ff000c0cf033303fd
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 22470247297
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43cc00c00cc3330fcc
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0f383f300fc0ff
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 22479847297
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fc3ce0fcc0ff3fc4cf10fc4fcc00c0ccc03c43f2
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 22486247297
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3ce0fcf33f3fc40f133c4ccc00c03303f303f2
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 22489447297
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcc3f20f3b03f3fc40f133c4fcc00c0ccc0cc40f2
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 22492647297
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1ccf303fcccff333ccc000c03f0ccc33033cc
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf32ccfc43ff1cffc403f1cc3c43cf1cf3c433f1
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f303f38cfce033cc03cecfcc803f203fc8c3ce
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffcc0ff33fccc03f33cfc0cff
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 22502247297
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff83f3c0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 22518247297
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc3f20ffb03f0fc40f133c4ccc00c03f03f30ff1
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 22521447297
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30fc83fec0fccf10fc4fcc00c0ccc03c4ff1
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 22524647297
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff83f3c0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 22527847297
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff83f3c0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 23747047297
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff0fcf03fc3fccf20fc8fcc00c0ccc03c4ff2
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 25027095297
noncomputable def c1171tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x138a807a7a800120196c70004e865b1caaaa01e9ea000069fa18000000000602aa480001808f120000602aaa800050c
noncomputable def c1171tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8f2a01e94f2aaa807a53c4e2a01e94f13188000e34aaaba7e9ea138ae9fa7a88f2ba7e9ea1318e9fae34
noncomputable def c1171tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2459540367272) c1171tlll c1171tllr
noncomputable def c1171tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c63a7e9fc0004e9fa7e04c6201e9fc00988003e4c4e2ba7e94f23cae9fa53c0013a7eb110098bf43e4c
noncomputable def c1171tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x262fd3f5140003f4fd2502623d3f5179550003d250000fd0ca055550003d25c554000f49631e0003d25
noncomputable def c1171tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1171tlrl c1171tlrr
noncomputable def c1171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932097393980) c1171tll c1171tlr
noncomputable def c1171trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x270fd3f5571553f4fd55e554fd3f55631e0f4fd55c5543d3f5579550f4fd5502703d3f5555553f4fd55
noncomputable def c1171trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26c000e65d31e000068f4c79a7e9a3e31e000048300000194e0800068653825554000120c0000ca7483
noncomputable def c1171trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2413301136725) c1171trll c1171trlr
noncomputable def c1171trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5543d3ebad5550f4faebc5543d3ebaf1550003aeb001201ce36c004e8738db5554000ebaf9550003aeb
noncomputable def c1171trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x262fd363ce31e3f4faeb026200363cf9553f4faeb8c783d3ebad5553f4faebc554fd3ebac09c3f4faeb
noncomputable def c1171trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41891986155) c1171trrl c1171trrr
noncomputable def c1171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41673832855) c1171trl c1171trr
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465942080853) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x69fa00f4fd3c7a7e86500cafd0c0018000), (unpackWindows 12 3 5 0x8c7804e23caa715aaaa98c4098f2aac554aaa80048000), c1171t⟩
theorem c1171tlll_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tlll.values = true := by
  decide +kernel
theorem c1171tllr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tllr.values = true := by
  decide +kernel
theorem c1171tll_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2459540367272) c1171tlll c1171tllr (by decide +kernel) c1171tlll_closed c1171tllr_closed
theorem c1171tlrl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tlrl.values = true := by
  decide +kernel
theorem c1171tlrr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tlrr.values = true := by
  decide +kernel
theorem c1171tlr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1171tlrl c1171tlrr (by decide +kernel) c1171tlrl_closed c1171tlrr_closed
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932097393980) c1171tll c1171tlr (by decide +kernel) c1171tll_closed c1171tlr_closed
theorem c1171trll_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trll.values = true := by
  decide +kernel
theorem c1171trlr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trlr.values = true := by
  decide +kernel
theorem c1171trl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2413301136725) c1171trll c1171trlr (by decide +kernel) c1171trll_closed c1171trlr_closed
theorem c1171trrl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trrl.values = true := by
  decide +kernel
theorem c1171trrr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trrr.values = true := by
  decide +kernel
theorem c1171trr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41891986155) c1171trrl c1171trrr (by decide +kernel) c1171trrl_closed c1171trrr_closed
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41673832855) c1171trl c1171trr (by decide +kernel) c1171trl_closed c1171trr_closed
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465942080853) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 25027111297
noncomputable def c1172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c1172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb3cd0ccb33203370cdff300f1c3c43cd
noncomputable def c1172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1172tll c1172tlr
noncomputable def c1172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf3c0cf333cfc8ff2ffc80f3
noncomputable def c1172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffffcf03fccfccff
noncomputable def c1172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1172trl c1172trr
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172tll_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tll.values = true := by
  decide +kernel
theorem c1172tlr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tlr.values = true := by
  decide +kernel
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1172tll c1172tlr (by decide +kernel) c1172tll_closed c1172tlr_closed
theorem c1172trl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172trl.values = true := by
  decide +kernel
theorem c1172trr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172trr.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1172trl c1172trr (by decide +kernel) c1172trl_closed c1172trr_closed
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 25027175297
noncomputable def c1173tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cc3c333f0cc0cf33f3f0000c330303cfc3f00c
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffdf03f43ffd3fff7ffcc03f303fcc3ff3000f1
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1173tll c1173tlr
noncomputable def c1173trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff3fcfcc0ff30ffcc33f3f00ccf0f3fc3ccf3f3
noncomputable def c1173trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03fff00fcc0fff03fcc3ff
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1173t⟩
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tll.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlr.values = true := by
  decide +kernel
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trl.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trr.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 25027191297
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3f70f103f43f2ff33ccc3f33c0c00c0c3033300f1
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc0ff0ffcfff3f33fcfcf3c0cccf30fcfff3
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 4547079357
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03cc3f30fc80cd00c80330034fcc03c4c0c00c0c30333030d
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 4547159357
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d03c4c3df0f7ccc3f33c0c00c3c303333fcc
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3f03fcf30fccff30fcbc3333f7cfdc0c8cf3
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 8387159357
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf403dff300f130f4cccf330c0c00c3c30f030fcc
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfc0ff3cc3f33fccc33f0cfcfdfcf4cfd0fc8cf3
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 21187159357
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7fcc03c4c3d3333ccc00c3c30f030fcc
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3f0ffcf30fccff30fcbc33fcf4cfdf3f4cf3
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 719871377
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc30e0fc800e00ccfcc03c4c0c00c0c3033300cd
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 719951377
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f1003f4c0fd0c03030cc000c03030cc0c033cc
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3300cc00f300fcc0f0e0c03b300e00c380033
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 745463377
noncomputable def c1181tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31c00c733cc3cf33f3cc3c333f0cc000c030cccc33033cc
noncomputable def c1181tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003733f13cfc7f3f13c3c7f0f1c03c430f1cc3c433f1
noncomputable def c1181tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1181tlll c1181tllr
noncomputable def c1181tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cdfcf37f0cd0cf3733cd0c33730cdf0034c0cdf0334f0cd
noncomputable def c1181tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfbc3f200cfb033e00fcb03f2c03c8c0f2f03c8c3f2
noncomputable def c1181tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1181tlrl c1181tlrr
noncomputable def c1181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1181tll c1181tlr
noncomputable def c1181trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3e3fcf8cf3ef3cf83f3efccf80f3e0ccfb333e3ccfb0f3e
noncomputable def c1181trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff8f3fefcff80ffef0ff833fe00ffb03fe30ffb33fe
noncomputable def c1181trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c1181trll c1181trlr
noncomputable def c1181trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcf03f330fcfc3f33fffbfffef3ff83ffecfff803f3
noncomputable def c1181trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cfcff3f303fcfcff3
noncomputable def c1181trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1181trrl c1181trrr
noncomputable def c1181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1181trl c1181trr
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1181t⟩
theorem c1181tlll_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlll.values = true := by
  decide +kernel
theorem c1181tllr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tllr.values = true := by
  decide +kernel
theorem c1181tll_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1181tlll c1181tllr (by decide +kernel) c1181tlll_closed c1181tllr_closed
theorem c1181tlrl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlrl.values = true := by
  decide +kernel
theorem c1181tlrr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlrr.values = true := by
  decide +kernel
theorem c1181tlr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1181tlrl c1181tlrr (by decide +kernel) c1181tlrl_closed c1181tlrr_closed
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1181tll c1181tlr (by decide +kernel) c1181tll_closed c1181tlr_closed
theorem c1181trll_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trll.values = true := by
  decide +kernel
theorem c1181trlr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trlr.values = true := by
  decide +kernel
theorem c1181trl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c1181trll c1181trlr (by decide +kernel) c1181trll_closed c1181trlr_closed
theorem c1181trrl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trrl.values = true := by
  decide +kernel
theorem c1181trrr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trrr.values = true := by
  decide +kernel
theorem c1181trr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1181trrl c1181trrr (by decide +kernel) c1181trrl_closed c1181trrr_closed
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1181trl c1181trr (by decide +kernel) c1181trl_closed c1181trr_closed
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 751863377
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f200fc8f0cd003c7c00dfc337f0cc0cf33f00c000c3f0303c3330031
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcc0ff3fc3cc33f33cfcc0f3efc0ccf33efc0f8333efccf8f0f3
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 751871377
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc33403f20c33730cd3c334f0cc0cf33f030000c0f030fc03000f1
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303fcf3033fc0ccf0f30ccfb333ef00f8f03efc0f80f3e
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 751895377
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3033c0c0c33cf000c3c30fcc3ff0
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337fcc3333ccc3f300f1
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330cf8f3efcf8c3e00c83f200fbc3e
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf33ccff3303cfcf3
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 751903377
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf033f0c3333cf000c3c30fcc3ff0
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dff3003103c4c0d
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0fc8c3ef0fbfcd3337ccd3f340f2
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3fcfbc33fccfcf3
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 751911377
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0fcbfcc03c4ccd3333ccc00c3c30f030fcc
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fcfbc33f0f833e3cf8cf3
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 751951377
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0fcbfcc03c4cfd3333ccc00c3c30f030fcc
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fcfbc33f0f833e3cf8cf3
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 751975377
noncomputable def c1188tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c1188tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7fccf3303cc3f300f1
noncomputable def c1188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1188tll c1188tlr
noncomputable def c1188trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330cf8f3efcf8c3e0cc83f200fbc3e
noncomputable def c1188trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf33ccff3303cfcf3
noncomputable def c1188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1188trl c1188trr
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1188t⟩
theorem c1188tll_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tll.values = true := by
  decide +kernel
theorem c1188tlr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tlr.values = true := by
  decide +kernel
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1188tll c1188tlr (by decide +kernel) c1188tll_closed c1188tlr_closed
theorem c1188trl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188trl.values = true := by
  decide +kernel
theorem c1188trr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188trr.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1188trl c1188trr (by decide +kernel) c1188trl_closed c1188trr_closed
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 751983377
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd03c43f1f3f7ccc3f33c0c00c3c303333fcc
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fccf3efcfbc3e0fc8c3e0cfbc33
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 18627095397
noncomputable def c1190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c1190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdff300f10337ccc3c33f0c3330fcc
noncomputable def c1190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1190tll c1190tlr
noncomputable def c1190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0ccf33fccc0333f37fcd0fc8c33
noncomputable def c1190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f0fccff3ffccc3f
noncomputable def c1190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1190trl c1190trr
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1190t⟩
theorem c1190tll_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tll.values = true := by
  decide +kernel
theorem c1190tlr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tlr.values = true := by
  decide +kernel
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1190tll c1190tlr (by decide +kernel) c1190tll_closed c1190tlr_closed
theorem c1190trl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190trl.values = true := by
  decide +kernel
theorem c1190trr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190trr.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1190trl c1190trr (by decide +kernel) c1190trl_closed c1190trr_closed
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 18627103397
noncomputable def c1191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf033f0c3333cf000c3c30fcc3ff0
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dff3003103c4c0d
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1191tll c1191tlr
noncomputable def c1191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30fcbc33fccffcd3337ccd3f340f2
noncomputable def c1191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0fccff3ffcfc3f
noncomputable def c1191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1191trl c1191trr
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1191t⟩
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tll.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tlr.values = true := by
  decide +kernel
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191trl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191trl.values = true := by
  decide +kernel
theorem c1191trr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191trr.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1191trl c1191trr (by decide +kernel) c1191trl_closed c1191trr_closed
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1192M : Machine 4 := unpackMachine4 18627175397
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4cfdff303cc3f300f13330ff0f030cf000c3c300fc3ccc
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffff330fc33f0fcccf3f3cfc330ff43f20cccff3
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 18627183397
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd03c43f1f3f7ccc3f33c0c00c3c303333fcc
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc3f33fcccf30fcbc33f3cfff3
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 707063437
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcfc0f23c337f0cd00fc800f10cff300313c3f00030fc0c3f03cfc3f3c00d
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 713471437
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcc03f2fc337c0f2f003800f10cff300313c3f00030fc0c3f03cfc3f0f0cd
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 719871437
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcdc033400f1ccff3f3fcc03c4f0fcfc3f3f030000c03030fc0f033fc
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcf0ff3c00cc0ff3f3fcc000ef003b03f2fc33403f2f0fc80033
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 726271437
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc00ec03bccd0334ccd0fcbffcf3f0ffcf0f003030c3c3033f00f1
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 729471437
noncomputable def c1198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cf000c3c30fcc3ff0
noncomputable def c1198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dfcc40f10c34331fff0c31f0c4f31
noncomputable def c1198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1198tll c1198tlr
noncomputable def c1198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec3c83f2cfcbfcd3337ccd3f340f2
noncomputable def c1198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcfcce033b0ce333b3ce
noncomputable def c1198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1198trl c1198trr
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198tll_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tll.values = true := by
  decide +kernel
theorem c1198tlr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tlr.values = true := by
  decide +kernel
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1198tll c1198tlr (by decide +kernel) c1198tll_closed c1198tlr_closed
theorem c1198trl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trl.values = true := by
  decide +kernel
theorem c1198trr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trr.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1198trl c1198trr (by decide +kernel) c1198trl_closed c1198trr_closed
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 751871437
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfc03ecc0cc03f23c337f0cd300f830cd0cff000f1fc0f000303c0c3f0303c3f330cd
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 758271437
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcf0f0cfc3ff03f03fc0cf000c3c30f3c3ff0
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f303fb0fe0ffbfcd0fc83cd3337ccd3f3703e
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 761471437
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcf3fec3f83fe3ff83f2c0f8fcdf3343cdff340fe
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 1987079437
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3fff3c03f3cfcfcfff20fcf3f2f3343f23fc8ff3
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 4547079437
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd3c3f033fc003c7303c000c0f030fc0c3f03c
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00ff03cc0ff33003c03f23c337f0cdc00c8c0f3
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 8387079437
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c3f3003fccd0334ccd0fcbffcf3f0ffcf0f003030c3c3033f00f1
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 21187079437
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcf0f0cfc3ff03f03fc0cf000c3c30f3c3ff0
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fffcd0fc83cd3337ccd3f343f3
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 707095437
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cffc3c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f20fcc3cd3f37fcd03c4ccdf3f0ffcfff3ccd
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 707103437
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3103c4ffc33f3cfcfff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc83f33f37fcd03cbf0d333430d3037c0d3c37ccd
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 710311437
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff303fccc3f0f0fcfc3f0f03cfc0f0c0f0000c3f030f03c030fc
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc4f0cd0cfc733f13cfc7f3fc003c733fcf0ff033fc3cff300f1
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3bcfcefcc380fcec3f38330eccc38c3f200fcb03f2f0fc8f30e
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3cff38ffcefff38cff3
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 716711437
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337ffc03c4ccd33f3cfc00c3c30f0f0ffc
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc383f33fcc30ec3c83f2cfc8f0e
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 719911437
noncomputable def c1210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff0f0fcfc3f033fc0c0f3303c000c0f030fc0c3f03c
noncomputable def c1210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcbf0cd00fcb03f20c33730cdfcff000f1c03c4f0cd
noncomputable def c1210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1210tll c1210tlr
noncomputable def c1210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ccf30efcc3800f3f0c38330e00c3b030e30c3b330e
noncomputable def c1210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f03cc0ff3c3fcfcff3
noncomputable def c1210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1210trl c1210trr
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1210t⟩
theorem c1210tll_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tll.values = true := by
  decide +kernel
theorem c1210tlr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tlr.values = true := by
  decide +kernel
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1210tll c1210tlr (by decide +kernel) c1210tll_closed c1210tlr_closed
theorem c1210trl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trl.values = true := by
  decide +kernel
theorem c1210trr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trr.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1210trl c1210trr (by decide +kernel) c1210trl_closed c1210trr_closed
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 726311437
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf0c3cf0f3f3cffc3f30f3c3c3000c0c303cc003c
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33c383f20c3bf0eff37ccd3f340cdfff00f13334332
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 729511437
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3403103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff0e03cc30e303bc0e3c383f200c80f23f37c0d3337ccdff3400e
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 732711437
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccf0ef03830efc383f2003bfcdf334fcd00c8c0e
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 742311437
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf3c3c3cf0cfcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccf3e0fc833efcf8fcdff37ccd03c4ccd0f34332
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 745511437
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff103c4cf1f3c7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcff3e0ff8ffe0fc833ef334fcdff34f3e
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 751911437
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcff3e0fc833e3cf8cf3
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 758311437
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf83f30fc833e3cfbccd3f343f1fff00f13337fcd
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 761511437
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc3cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30cf8f3efcfbfcd0ccbccd0334ccd3f343f2
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 764711437
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdfff3cfc3ff00f1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe33fbcfe3ff8f3efcf83f2ff340f20cf80fe
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 8387119437
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfcf0cfc30f3ff000f3c3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0fcc3f20ccc30f3f37ccd0f340cdfff00f13337fcd
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 9667119437
noncomputable def c1221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4ffcfcf0cfcf3f3ffc
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1221tll c1221tlr
noncomputable def c1221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23f37fcd03cbccdf0340cd33343cd
noncomputable def c1221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f0ccc3f3003fc0f
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1221t⟩
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tll.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tlr.values = true := by
  decide +kernel
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221trl.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221trr.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 21187119437
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0fc83f30cffccd3f343f1fff00f13337fcd
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 22467119437
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfcf0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0ccc3f30cfcfcdff37ccd0334ccd0f343f2
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 726343437
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc3ff3f3c0cf0f3c33f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3383f3fff43f2333bcfd0ff7c3df0c40f133f4ffd
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 729543437
noncomputable def c1225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c1225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c43313ff3ffcf0c7f31
noncomputable def c1225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1225tll c1225tlr
noncomputable def c1225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3dffc7c3d0cf7f3d
noncomputable def c1225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bcce03c83f233383ce
noncomputable def c1225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1225trl c1225trr
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1225t⟩
theorem c1225tll_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tll.values = true := by
  decide +kernel
theorem c1225tlr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tlr.values = true := by
  decide +kernel
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1225tll c1225tlr (by decide +kernel) c1225tll_closed c1225tlr_closed
theorem c1225trl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225trl.values = true := by
  decide +kernel
theorem c1225trr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225trr.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1225trl c1225trr (by decide +kernel) c1225trl_closed c1225trr_closed
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 732743437
noncomputable def c1226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c7cf1ffc7c31f3f0ffcfff3f31
noncomputable def c1226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1226tll c1226tlr
noncomputable def c1226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0fc800e303bffd33f7cfd3ff4032
noncomputable def c1226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffce03cfcce3c3bf0e3338fce
noncomputable def c1226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1226trl c1226trr
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1226t⟩
theorem c1226tll_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tll.values = true := by
  decide +kernel
theorem c1226tlr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tlr.values = true := by
  decide +kernel
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1226tll c1226tlr (by decide +kernel) c1226tll_closed c1226tlr_closed
theorem c1226trl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226trl.values = true := by
  decide +kernel
theorem c1226trr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226trr.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1226trl c1226trr (by decide +kernel) c1226trl_closed c1226trr_closed
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 758343437
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbcfd03c7c3d33f43f2
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 761543437
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c4cfc00c3c30f0f3cfc
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfef3f8ffd33f7cfd0ff7ffd
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 764743437
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c4cfc00c3c30f0f3cfc
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe33f7cfd0fcbcfe
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 710351437
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0f1f03f0f0fc0cff3303cfc0f0f030000c3c030fc0c0c0fc
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf380ff30cf3b33ce3cf3803f23c038f0fd0c3f730fdfc3f7f00e
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 719951437
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f433fc003c7f03c000c33030fc0c0f0fc
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccc033f00cf300e3c3f7f0fd00fcbf00e
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 732751437
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c3030f0cfc
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc0e03cc00ef3f40320fc8c0e
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 751951437
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc3f30fc8cfdf3f7c3efff3cfc3ff3c3c00c3c3033f00f1
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 764751437
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfe0fcbc3e33f83fe
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 4547159437
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf30fcc3f2f3f703233cc0f13ff3ffc33f0030f0c3c3cf3f0cfd
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 707175437
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20fcccfdfff00f1f3f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 707183437
noncomputable def c1237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfffd0fc83fd33f7cfd3ff40f13ff3ffc33f0030f0c3c3cf3f03f1
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1237t⟩
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  decide +kernel
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 710391437
noncomputable def c1238tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f000fcc03f0c0fc0c0f3303c000c0f030fc0c3f03c
noncomputable def c1238tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f700f10c3f730fd3cff3f3fcfc3f033fcccff000f1
noncomputable def c1238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c1238tll c1238tlr
noncomputable def c1238trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf38c3cef0f3833cef0fc803ce00fcb03f230fcb03ce
noncomputable def c1238trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcf380ff3c3fcfcff3
noncomputable def c1238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1238trl c1238trr
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1238t⟩
theorem c1238tll_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tll.values = true := by
  decide +kernel
theorem c1238tlr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tlr.values = true := by
  decide +kernel
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c1238tll c1238tlr (by decide +kernel) c1238tll_closed c1238tlr_closed
theorem c1238trl_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238trl.values = true := by
  decide +kernel
theorem c1238trr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238trr.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1238trl c1238trr (by decide +kernel) c1238trl_closed c1238trr_closed
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 716791437
noncomputable def c1239tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fcfcff3f0fc0cff333fc0c0f3f03c000c0f030fc0c0f0fc
noncomputable def c1239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20003803f2c0fc8c3f23c3f7f0fdc03c430fdcc3f40032
noncomputable def c1239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1239tll c1239tlr
noncomputable def c1239trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce3cf38c3cef0f3833cef033803ce0033b00ce3033b03ce
noncomputable def c1239trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff3003cf00f303fcfcff3
noncomputable def c1239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1239trl c1239trr
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1239t⟩
theorem c1239tll_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tll.values = true := by
  decide +kernel
theorem c1239tlr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tlr.values = true := by
  decide +kernel
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1239tll c1239tlr (by decide +kernel) c1239tll_closed c1239tlr_closed
theorem c1239trl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239trl.values = true := by
  decide +kernel
theorem c1239trr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239trr.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1239trl c1239trr (by decide +kernel) c1239trl_closed c1239trr_closed
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 726391437
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcc3cefff43f23f3bcfd0ff40f13ff3ffc33f4ffd
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 729591437
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c433dfff3cfc3ff0331fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f30f38ccef338fce0fcbffd03cbcfdfcf4cfd3ff40ce
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 732791437
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40f133f4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff380f30f38f0efc38fcef03800e3038332fff40320fc830e
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 742391437
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffe0fc8cfdf3f43fefff3cfc3ff3c3c00c3c3033f00f1
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 745591437
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff83f2f3f4ffdfff43fe
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 758391437
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff83f20fc4cfdf3f43fe
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 761591437
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefffbffdf3f43fd3ff43f2
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 764791437
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffe0fc8cfdf3f43fefff3cfc3ff3c3c00c3c3033f00f1
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 8387199437
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f3fff43f20f3fcfd0ff40f13ff3ffc33f4ffd
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 9667199437
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf433103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c3f3033fccf0fcbffd03cbcfdfcf4cfd3ff40f3
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 21187199437
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f20fc4cfdf3f43f3
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 22467199437
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffdf3f43fd3ff43f2
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 710255457
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c4f0cd0c0c73031003c433fcccff3003c000c0003cf00f3f3fc
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff30033b00ce00fcb03f2f0fcbc0ce
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 713455457
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400f1c03c7000dccff3f3fc000c3c03c0cff33031
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3c3fcfcff33ffcfc0ce00fcb03f2f0fc80ff3
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 716655457
noncomputable def c1254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33031ccff0f3fcfcff3303c000c3c03c0c0f033fc
noncomputable def c1254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2c00c803f2c0fcbf0cd003c700f13c3340032
noncomputable def c1254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1254tll c1254tlr
noncomputable def c1254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3cc33800f3c03cfc0cec0038c00e3033830ce
noncomputable def c1254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1254trl c1254trr
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1254t⟩
theorem c1254tll_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tll.values = true := by
  decide +kernel
theorem c1254tlr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tlr.values = true := by
  decide +kernel
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1254tll c1254tlr (by decide +kernel) c1254tll_closed c1254tlr_closed
theorem c1254trl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254trl.values = true := by
  decide +kernel
theorem c1254trr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254trr.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1254trl c1254trr (by decide +kernel) c1254trl_closed c1254trr_closed
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 726255457
noncomputable def c1255tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9616ee5cc4d605bb973009a80ae9c0026b7bba70009600ae5cc0012e996a7000496ee9b000000000601358000058c00120196a70004deee9b0
noncomputable def c1255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5dd3c254b160016ee40005dd3281026a000e05409addd381500017bba782b05800028102597bb97313585eee5cc00317bb97300000003281
noncomputable def c1255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245270476) c1255tll c1255tlr
noncomputable def c1255trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ddd365500000194e0ab05def7bb906177bdeee400495d3655ac165bdeee418596f7bb9ac1602deee418580b7bb94b165bdeee52c5def7bb9
noncomputable def c1255trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1329d20d3585ef772e00317bddcb80000ca74834d605bddcb800c16f772e4d600015cb809600b772e02585bddcb80965ef772e
noncomputable def c1255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61232002) c1255trl c1255trr
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289967336377) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbdee5bdc05bddd3bddc5bb80573a6500ca00140018000), (unpackWindows 6 3 5 0xc01354d6004b00048000), c1255t⟩
theorem c1255tll_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tll.values = true := by
  decide +kernel
theorem c1255tlr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tlr.values = true := by
  decide +kernel
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245270476) c1255tll c1255tlr (by decide +kernel) c1255tll_closed c1255tlr_closed
theorem c1255trl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255trl.values = true := by
  decide +kernel
theorem c1255trr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255trr.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61232002) c1255trl c1255trr (by decide +kernel) c1255trl_closed c1255trr_closed
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289967336377) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 729455457
noncomputable def c1256tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c5646ac1cb74591ab072dc0016ac1cb70071ab072dc5646ac0004806599c00125ac6671cb7000058c00000000601cb700001804cdc0001630004c6b199c
noncomputable def c1256tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x133745915d472dc5ac5751cb715915d44cdc5645751cb745915d44cdc0015751cb700715d472dc5ac6ac1cb746b1ab072dc001575133700715d4
noncomputable def c1256tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3025738416) c1256tlll c1256tllr
noncomputable def c1256tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16e580038b99b96000e2e66e580007150266000dc54000322cb259b960000a04000000328172dd1ac575133746b15d45b960000a056e58000715
noncomputable def c1256tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26e5d62c8b9026758b22e66e5b22c8b90266c8b22e56e5d62c8b99b9638b22e40998e2c8b99b9602b22e409980ac8b95b9638b22e56e5b22c8b9
noncomputable def c1256tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1573435132089) c1256tlrl c1256tlrr
noncomputable def c1256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320457803220) c1256tll c1256tlr
noncomputable def c1256trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b9602b1d156e58e2c7455b96000dd166e580037455b9602b1d166e5b2358b95b9758d62e66e58e358b99b9602d62e56e58e358b95b96c8d62e66e5d6358b9
noncomputable def c1256trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x998e357455b96c8d5d1409980b57455b9638d5d166e58e357459b9758b1d156e580b57455b96c8b1d166e5b22c7455b9758b1d166e580b5745
noncomputable def c1256trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2672960915269) c1256trll c1256trlr
noncomputable def c1256trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb7007162e4cdc01c58b800046b138272dc00158b9337000562e026758d5d1400032358d90266c8d5d156e5d6357459b9758d5d140000065382
noncomputable def c1256trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xca74830001589d20d33746b162e00125645938004c59164e72dc5ac58b933716b162e4cdc56458b9cb7459162e4cdd16458b9cb746b162e
noncomputable def c1256trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973291652654) c1256trrl c1256trrr
noncomputable def c1256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2672998700869) c1256trl c1256trr
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1573435168953) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5635646a38d405ac6b12d631644ac88071ac58c8b071600ac00ca00140018000), (unpackWindows 7 3 5 0x4cd337396e9b96b72c0048000), c1256t⟩
theorem c1256tlll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlll.values = true := by
  decide +kernel
theorem c1256tllr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tllr.values = true := by
  decide +kernel
theorem c1256tll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3025738416) c1256tlll c1256tllr (by decide +kernel) c1256tlll_closed c1256tllr_closed
theorem c1256tlrl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlrl.values = true := by
  decide +kernel
theorem c1256tlrr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlrr.values = true := by
  decide +kernel
theorem c1256tlr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1573435132089) c1256tlrl c1256tlrr (by decide +kernel) c1256tlrl_closed c1256tlrr_closed
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320457803220) c1256tll c1256tlr (by decide +kernel) c1256tll_closed c1256tlr_closed
theorem c1256trll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trll.values = true := by
  decide +kernel
theorem c1256trlr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trlr.values = true := by
  decide +kernel
theorem c1256trl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2672960915269) c1256trll c1256trlr (by decide +kernel) c1256trll_closed c1256trlr_closed
theorem c1256trrl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trrl.values = true := by
  decide +kernel
theorem c1256trrr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trrr.values = true := by
  decide +kernel
theorem c1256trr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973291652654) c1256trrl c1256trrr (by decide +kernel) c1256trrl_closed c1256trrr_closed
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2672998700869) c1256trl c1256trr (by decide +kernel) c1256trl_closed c1256trr_closed
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1573435168953) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 735855457
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fcf03f3f3f0300f3c03cfc3c033f0000c0c0303c3c0f3f0
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33730f1cc03430cdcc0c400f130ff3c3fc0cff030f1
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0338ffcd00fc8c0ce03f343fcd0cf3733cd3cf373fcd
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3f33cfcccff33cccccf33330f3bc3ce0cccc0f33
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 742255457
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0310cff330313c0c4f03c000c3c03ccc0f3f03c
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccf0fefc3f830fe3c33403f2f03fb30fe
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 745455457
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03400f10c3c730f1f00f033fc000c0c030300f33031
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ff8c3fef0ff8c0fecc334f0cd00fcbc0fe
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 758255457
noncomputable def c1260tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fcf0ff3c03c00ff303fc3cfc3f3f0000c033f0ccfc0c03c
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33430cdcc334f0cdcc0c400f1ccff0f3fcfcff300f1
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1260tll c1260tlr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcbffcd00fcb03f20ff373fcdc3f34cfcdf3f34ffcd
noncomputable def c1260trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff3303fbc0fe03fcfcff3
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1260t⟩
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tll.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlr.values = true := by
  decide +kernel
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trl.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trr.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 761455457
noncomputable def c1261tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d570005ab4001256c6670004c5b199c4cdc0016ad1d57000058c00000000601d5700001804cdc0001630004806599c
noncomputable def c1261tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d5745b1ab4b55c56c6ad000b15b1ab44cdd16c6ad133715b1ab44cdc01c6ad1d570071ab4b55c01c6ad1d5715b1ab4
noncomputable def c1261tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115730361012) c1261tlll c1261tllr
noncomputable def c1261tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26ea80038b9abaa0001c5409980037150000d8b6c940000003281002d16c6ad26e58000281ab960000a066ea8000715
noncomputable def c1261tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5aa38b62e66ea8e2d8b9abaa38b62e416a80ad8b9026602b62e66ea80ad8b9abaa02b62e40998e2d8b9
noncomputable def c1261tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949166151865) c1261tlrl c1261tlrr
noncomputable def c1261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115803417268) c1261tll c1261tlr
noncomputable def c1261trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16a80ad745026602b5d166ea80ad745abaa02b5d166ea80037459baad8b62e6aeab62d8b905aad8b62e6aea8003745
noncomputable def c1261trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65382abaad8b5d1416ab62d7450000d8b6364099b62d7459baa38b5d16aea8e2d74505aa38b5d166eab62d745
noncomputable def c1261trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41219708741) c1261trll c1261trlr
noncomputable def c1261trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x133715b16d64cdc01c5b59d5700716d6b55c01c5b5800495b16ce4cdc0015ab9d5700056aeb55c0015ab8004c5b16ce
noncomputable def c1261trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd89d20c00b45b16d60000329d20dd5745b16d6b55c56c5b5800b15b16d64cdd16c5b5ad5745b16d6
noncomputable def c1261trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016241456854) c1261trrl c1261trrr
noncomputable def c1261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73077634) c1261trl c1261trr
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41261652153) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22d895b100e2d8b471680ad00ca00140018000), (unpackWindows 10 3 5 0xb02d5abab3754099daae755c99b80048000), c1261t⟩
theorem c1261tlll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlll.values = true := by
  decide +kernel
theorem c1261tllr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tllr.values = true := by
  decide +kernel
theorem c1261tll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115730361012) c1261tlll c1261tllr (by decide +kernel) c1261tlll_closed c1261tllr_closed
theorem c1261tlrl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlrl.values = true := by
  decide +kernel
theorem c1261tlrr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlrr.values = true := by
  decide +kernel
theorem c1261tlr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949166151865) c1261tlrl c1261tlrr (by decide +kernel) c1261tlrl_closed c1261tlrr_closed
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115803417268) c1261tll c1261tlr (by decide +kernel) c1261tll_closed c1261tlr_closed
theorem c1261trll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trll.values = true := by
  decide +kernel
theorem c1261trlr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trlr.values = true := by
  decide +kernel
theorem c1261trl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41219708741) c1261trll c1261trlr (by decide +kernel) c1261trll_closed c1261trlr_closed
theorem c1261trrl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trrl.values = true := by
  decide +kernel
theorem c1261trrr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trrr.values = true := by
  decide +kernel
theorem c1261trr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016241456854) c1261trrl c1261trrr (by decide +kernel) c1261trrl_closed c1261trrr_closed
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73077634) c1261trl c1261trr (by decide +kernel) c1261trl_closed c1261trr_closed
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41261652153) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 1987063457
noncomputable def c1262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc33f3cfc00c00fcc3f03fc
noncomputable def c1262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0340cdc33700d03c70f10034c0d
noncomputable def c1262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1262tll c1262tlr
noncomputable def c1262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf2f3c83f2ff340f20f373cd3f370f2
noncomputable def c1262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cff3ffc83f3cfcfff3
noncomputable def c1262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1262trl c1262trr
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1262t⟩
theorem c1262tll_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tll.values = true := by
  decide +kernel
theorem c1262tlr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tlr.values = true := by
  decide +kernel
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1262tll c1262tlr (by decide +kernel) c1262tll_closed c1262tlr_closed
theorem c1262trl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262trl.values = true := by
  decide +kernel
theorem c1262trr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262trr.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1262trl c1262trr (by decide +kernel) c1262trl_closed c1262trr_closed
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 3267063457
noncomputable def c1263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4ffc00c0cfcf3f3ffc
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f340cd003700df0370cd
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1263tll c1263tlr
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fff3cfccff30f3fff2cfc8ff2f3c80f2c3c8cf20fc83f3
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1263t⟩
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  decide +kernel
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 5827063457
noncomputable def c1264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff0031c0c7cfc00c0c3033f0ffc
noncomputable def c1264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cdcf340cd003700df0370cd
noncomputable def c1264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1264tll c1264tlr
noncomputable def c1264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fcbff200cc3f2c3c8cf2f3cb3f2
noncomputable def c1264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf3fcfff3003f0cf
noncomputable def c1264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1264trl c1264trr
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264tll_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tll.values = true := by
  decide +kernel
theorem c1264tlr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tlr.values = true := by
  decide +kernel
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1264tll c1264tlr (by decide +kernel) c1264tll_closed c1264tlr_closed
theorem c1264trl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264trl.values = true := by
  decide +kernel
theorem c1264trr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264trr.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1264trl c1264trr (by decide +kernel) c1264trl_closed c1264trr_closed
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1265M : Machine 4 := unpackMachine4 9667063457
noncomputable def c1265tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d67b8eeb12ae9ee3bac4b3a7b8eeb11d69963bac44d6658eeb12759963bac40013b8eeb12ae9963bac49d660016b10004963bac4b3a60016b10000000018000120196a72ae98005ac44d660016b12ce9963bac4
noncomputable def c1265tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9d7002c76c6cec00b1db14d7002c76c40006e2cc25b3ac0001c5409a8003715abb002c76c6b3a80007154d5c0001435d3a8000715759c0000a05d69ee3bac4ab940000a0675700002810000000ca06aeb0000715
noncomputable def c1265tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704200153796) c1265tlll c1265tllr
noncomputable def c1265tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d5c58b31367576e3bb45759db8eed15d67163bb454d5c58eed16757163bb454d5db8eed167570005b4575b11dc76c53570005b454d711dc76c400c4771db1abb11dc76c6cec4771db19d711dc76c5d670005b45
noncomputable def c1265tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb3adb8b3136d3aee2cc4dabadb8b3135d3aee2cc4d759db8b313409aee2cc4dacebb8b31353576e2cc4dabac58b3136ceb162cc4dacea58b3135d67162cc4d026a58b3135d3a962cc4db4ea58b31367576e2cc4d
noncomputable def c1265tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703436729421) c1265tlrl c1265tlrr
noncomputable def c1265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2021856583089) c1265tll c1265tlr
noncomputable def c1265trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xacea00162ea75700058aa74ea00162e80000065382abad1dc5db6ceb477176d4d5c00162aab3ac77176d026b1dc5db5d3ac77176dabac02c5db5d3a80b176dacea02c5db6d3a80b176db3ac02c5db6d3ac77176d
noncomputable def c1265trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x26bb8ee38a7576e3b8e2759db8ee3880006e3b8e2abac58ee38aceb163b8e24d5db8ee38ab3a963b8e2026a58ee389d3a963b8e29d5c58ee38aaeb00058bab3ac00162e9357163b8e2759c58ee38ad3a963b8e2
noncomputable def c1265trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3108079950010) c1265trll c1265trlr
noncomputable def c1265trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb3ad1dc66eed3ac7719bbabad1dc66edd3ac7719bbb4ea02c66ec09ac7719bbaceb1dc66edd3a80b19bb00011dc520c09a80b19bbb3adb8ee38ab3aee3b8e2b4ebb8ee38aaeb6e3b8e20000329d20eb3a80b19bb
noncomputable def c1265trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x759d1dc676d35747719db9d5d1dc676e75700b19db75a71dc595d35700b19db759c02c676d359c771657aba71dc595ece9c77165775a602c595ece980b16574d6602c595e75980b165700131dc595e759c771657
noncomputable def c1265trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2948898428503) c1265trrl c1265trrr
noncomputable def c1265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008683886818) c1265trl c1265trr
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41474004845) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdc7658ee3b880b100ca00140018000), (unpackWindows 16 3 5 0xb3ad575ad3ad67574ea04d5d69ceb34d67674eae9bace9d5c9ab80048000), c1265t⟩
theorem c1265tlll_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tlll.values = true := by
  decide +kernel
theorem c1265tllr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tllr.values = true := by
  decide +kernel
theorem c1265tll_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704200153796) c1265tlll c1265tllr (by decide +kernel) c1265tlll_closed c1265tllr_closed
theorem c1265tlrl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tlrl.values = true := by
  decide +kernel
theorem c1265tlrr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tlrr.values = true := by
  decide +kernel
theorem c1265tlr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703436729421) c1265tlrl c1265tlrr (by decide +kernel) c1265tlrl_closed c1265tlrr_closed
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2021856583089) c1265tll c1265tlr (by decide +kernel) c1265tll_closed c1265tlr_closed
theorem c1265trll_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trll.values = true := by
  decide +kernel
theorem c1265trlr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trlr.values = true := by
  decide +kernel
theorem c1265trl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3108079950010) c1265trll c1265trlr (by decide +kernel) c1265trll_closed c1265trlr_closed
theorem c1265trrl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trrl.values = true := by
  decide +kernel
theorem c1265trrr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trrr.values = true := by
  decide +kernel
theorem c1265trr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2948898428503) c1265trrl c1265trrr (by decide +kernel) c1265trrl_closed c1265trrr_closed
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008683886818) c1265trl c1265trr (by decide +kernel) c1265trl_closed c1265trr_closed
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41474004845) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 12227063457
noncomputable def c1266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc4031c0c4ffc33f3cfcfff0ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c1266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf37ccd0f370cdfc340cd333430dc037c0dcfc40f1c3c43f1003730d
noncomputable def c1266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1266tll c1266tlr
noncomputable def c1266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333ccccc3300cf033f0ccff20fcb3f233cbfcd03cb0f2f3cbff2
noncomputable def c1266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3ff0fcc3cf0f0f3fc0fc03cc0fffcc3f3cfccff3003c30f
noncomputable def c1266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1266trl c1266trr
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tll_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tll.values = true := by
  decide +kernel
theorem c1266tlr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tlr.values = true := by
  decide +kernel
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1266tll c1266tlr (by decide +kernel) c1266tll_closed c1266tlr_closed
theorem c1266trl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266trl.values = true := by
  decide +kernel
theorem c1266trr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266trr.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1266trl c1266trr (by decide +kernel) c1266trl_closed c1266trr_closed
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 14787063457
noncomputable def c1267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4ffc00c0cfcf3f3ffc
noncomputable def c1267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f340cd003700df0370cd
noncomputable def c1267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1267tll c1267tlr
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffff2cfc8ff2f3c80f2c3c8cf20fc83f3
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267tll_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tll.values = true := by
  decide +kernel
theorem c1267tlr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tlr.values = true := by
  decide +kernel
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1267tll c1267tlr (by decide +kernel) c1267tll_closed c1267tlr_closed
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 16067063457
noncomputable def c1268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ffc00c0cfcf3f3ffc
noncomputable def c1268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cdc037c0d0334ccd
noncomputable def c1268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1268tll c1268tlr
noncomputable def c1268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf2ff340f2c3cbcf2
noncomputable def c1268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c1268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1268trl c1268trr
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tll_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tll.values = true := by
  decide +kernel
theorem c1268tlr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tlr.values = true := by
  decide +kernel
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1268tll c1268tlr (by decide +kernel) c1268tll_closed c1268tlr_closed
theorem c1268trl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268trl.values = true := by
  decide +kernel
theorem c1268trr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268trr.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1268trl c1268trr (by decide +kernel) c1268trl_closed c1268trr_closed
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 18627063457
noncomputable def c1269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1f3f0ffc00c3c3033f3ffc
noncomputable def c1269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cdcf370cdc037c0d0334ccd
noncomputable def c1269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1269tll c1269tlr
noncomputable def c1269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fcbff2f0cc3f2c3c8cf2f3cb3f2
noncomputable def c1269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff3fcfff3f0ffcff
noncomputable def c1269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1269trl c1269trr
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1269t⟩
theorem c1269tll_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tll.values = true := by
  decide +kernel
theorem c1269tlr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tlr.values = true := by
  decide +kernel
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1269tll c1269tlr (by decide +kernel) c1269tll_closed c1269tlr_closed
theorem c1269trl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269trl.values = true := by
  decide +kernel
theorem c1269trr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269trr.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1269trl c1269trr (by decide +kernel) c1269trl_closed c1269trr_closed
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 21187063457
noncomputable def c1270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff03ffccfff0cffc03ff30ffcf3ff0f3fc0cff333fc3c3f000300c3f330fcfc3f3f3fc
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cdfc33433cdf0337f00d30334f0cdf003700f1c0037c031000c70031003c4f00d
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1270tll c1270tlr
noncomputable def c1270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f3c0fccc3f3f0fcb03f230fc803f3fc3cbc0f23c3cb00f2fcf3400f2303c803f2
noncomputable def c1270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ffccffcf3fffffcf3ff33ffcc33fff3fcf0ff333fcff3f3ccfccf3f303fcc3ff3
noncomputable def c1270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1270trl c1270trr
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1270t⟩
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tll.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlr.values = true := by
  decide +kernel
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270trl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trl.values = true := by
  decide +kernel
theorem c1270trr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trr.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1270trl c1270trr (by decide +kernel) c1270trl_closed c1270trr_closed
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 22467063457
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003700f100037c031000c70031003c4f3fc0cff333fc3c3f000300c3f330fcfc3f3f3fc
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcdf3f343fcdc3f37c3cd03f34cfcdc0f37f0cd00f3700cdfc03400cd3c334c3cd
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f3c0fccc3f3f0fcb03f230fc803f3fc3cbc0f23c3cb00f2fff3400f2303c803f2
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ffccffcf3fffffcf3ff33ffcc33fff3fcf0ff333fcff3f3ccfccf3f303fcc3ff3
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 25027063457
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4ffc00c0cfcf3f3ffc
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f340cd003700df0370cd
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1272tll c1272tlr
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffff2cfc8ff2f3c80f2c3c8cf20fc83f3
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 713471457
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00c8f0cdc00cbc00d003c4c00dfc034f0310cff300313c3f00030cc0f3f03cfc3f3f031
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcc33f33c3cff0f3ccfccc0f33c33bf0ce0c33bc0f200fcbc00ecc33bc0f3
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 719871457
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc33700f10033700cdccff3f3fc000c030300cff000f1
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff3f00380033c0fcbc3f20003b0033
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 726271457
noncomputable def c1275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfc0cf0f3cfcf0f30fcc3c3000c0c300cc3c3c
noncomputable def c1275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0334ff1ffc7c0d03c4cf1fff3c31fcc7cf1
noncomputable def c1275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1275tll c1275tlr
noncomputable def c1275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3b3f2003b00ecccb0f2f337fcdc0c83f2
noncomputable def c1275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f3cf38fce333bcce0f3bfce
noncomputable def c1275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1275trl c1275trr
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1275t⟩
theorem c1275tll_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tll.values = true := by
  decide +kernel
theorem c1275tlr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tlr.values = true := by
  decide +kernel
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1275tll c1275tlr (by decide +kernel) c1275tll_closed c1275tlr_closed
theorem c1275trl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275trl.values = true := by
  decide +kernel
theorem c1275trr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275trr.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1275trl c1275trr (by decide +kernel) c1275trl_closed c1275trr_closed
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 729471457
noncomputable def c1276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ffc30c7c3133f3cfc00c3c3cfcf0ffc
noncomputable def c1276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd0c34f0dfc37ff1fcc40f1f3c7c0d
noncomputable def c1276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1276tll c1276tlr
noncomputable def c1276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33b00ecc380cec3c83f2c0cb33203cb3f2
noncomputable def c1276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcffcef33b3ce3f38cf3
noncomputable def c1276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1276trl c1276trr
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1276t⟩
theorem c1276tll_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tll.values = true := by
  decide +kernel
theorem c1276tlr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tlr.values = true := by
  decide +kernel
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1276tll c1276tlr (by decide +kernel) c1276tll_closed c1276tlr_closed
theorem c1276trl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276trl.values = true := by
  decide +kernel
theorem c1276trr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276trr.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1276trl c1276trr (by decide +kernel) c1276trl_closed c1276trr_closed
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 735871457
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fcbc00e3c0cc00f1000c3f0300cff0f0cd
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 751871457
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc0ff300fc8c03ef00f830cdcc33433fc000c0f030003c4f0cd
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 758271457
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33343f1f037c313ff3ffc03c4cfcffc3c3c0fc003033c3cf03fc03fc
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333cfcf30ff8cfef3fb3fe03f83f2c0fbfcd0f34fcdc0cb0fe
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 761471457
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcdf3343cdffc43f13fc7c0d33c7c3103c4cfc00c3c3c3ff3cf1
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f3fffb3fe3ff8cf3f3fb0fe33fb03ec0c83f203f83fe
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 1987079457
noncomputable def c1281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc003c433fcccff0f3fcc0ff0c3fc000c3003000ff3c3fc
noncomputable def c1281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc803f2c0fc8c3f2cc334f0cd303c7c0f10c337f0cd
noncomputable def c1281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1281tll c1281tlr
noncomputable def c1281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcfcff30ffcf3ff303fcf0ff3ccfc8f3f2fcfc8cff3
noncomputable def c1281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3003fc00f03f3fcfcf
noncomputable def c1281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1281trl c1281trr
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1281t⟩
theorem c1281tll_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tll.values = true := by
  decide +kernel
theorem c1281tlr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tlr.values = true := by
  decide +kernel
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1281tll c1281tlr (by decide +kernel) c1281tll_closed c1281tlr_closed
theorem c1281trl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281trl.values = true := by
  decide +kernel
theorem c1281trr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281trr.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1281trl c1281trr (by decide +kernel) c1281trl_closed c1281trr_closed
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 3267079457
noncomputable def c1282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff003103c7cfc00c0c3033f0ffc
noncomputable def c1282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb3cdff37ccdf0340cdc3343cd
noncomputable def c1282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1282tll c1282tlr
noncomputable def c1282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3c0cc3f3cfcfff20fcb3f23fc8033
noncomputable def c1282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf003f00f033c3cf
noncomputable def c1282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1282trl c1282trr
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1282t⟩
theorem c1282tll_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tll.values = true := by
  decide +kernel
theorem c1282tlr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tlr.values = true := by
  decide +kernel
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1282tll c1282tlr (by decide +kernel) c1282tll_closed c1282tlr_closed
theorem c1282trl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282trl.values = true := by
  decide +kernel
theorem c1282trr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282trr.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1282trl c1282trr (by decide +kernel) c1282trl_closed c1282trr_closed
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 5827079457
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2ff343f2c337c0d0337ccd03c4ffcfff0cfc00c0c30f3f30f1
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcf033ffc80330fcc00f
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 8387079457
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003c0ff33c33403f20003c00f100334f030000c030300cff030cd
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 12227079457
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f00fc8f03303fcc00f1000c3f0300cff0f0cd
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 14787079457
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0334f0cdc03c400cdc033733fcfcff33030000c030300cff000f1
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003ff00fcfff3fffcc003f03fcf0ff300fcb03f2f0fcbcff3
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 18627079457
noncomputable def c1287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c4cfc00c0c30f0c3cfc
noncomputable def c1287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcbccd03370cd3337fcd
noncomputable def c1287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1287tll c1287tlr
noncomputable def c1287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3c0ccc33f0cf3f3
noncomputable def c1287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0ff0ff33fc3ff
noncomputable def c1287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1287trl c1287trr
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tll_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tll.values = true := by
  decide +kernel
theorem c1287tlr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tlr.values = true := by
  decide +kernel
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1287tll c1287tlr (by decide +kernel) c1287tll_closed c1287tlr_closed
theorem c1287trl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trl.values = true := by
  decide +kernel
theorem c1287trr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trr.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1287trl c1287trr (by decide +kernel) c1287trl_closed c1287trr_closed
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 21187079457
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf34f3cd03fc43ffc003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc033fc
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc0ff3f00fc03f20ff34ffcd03fcbc0ff
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 713495457
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1ffc7f313ff3c3103c4c3c3cf033000c0c303cc0cfc
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f3ff343f2333b0cdf337f0df03730d03373cd
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 726295457
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ffcf0c7f310cf0f3c00c033030f0cfc
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0fcc3f233383cefc37ccd3fc7ff1f037fcd
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 729495457
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4cfc00c0c3c3cf0ffc
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cce3f3bccdf03430dfc37fcd
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 732695457
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7f3103c7cf133f0ffc00c0c3c3cf3c31
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f300c83f2fc37ccdff3430e
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 758295457
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13ff3c3103c4f3c33f0c3c00c03f00cf03fc
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30fc8cfe0ffbccd3f37c0d3fc7ff13337fcd
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 761495457
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f13cf0cfc00c033030f0ffc
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ff83cdf037f0df337fcd
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 764695457
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3103c4cfc00c0c3c3cf0ffc
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff83f2f037ccdff34cfe
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 707103457
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303c83f2f334f0dfc37fcd30340f10034ffc00c0cfc00c7c0d
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 710311457
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf10fc4ffc33f03fc03c43f0cfc00f000c3030c3c00fc
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0fcc30e0038c0e3c38fcdff34ccd3037c0df3343f2
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 726311457
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc4cfc00c033000f0ffc
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf0e03383f2fc37ccdff34c0e
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 729511457
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x37c0d03c7cf1ffc4ffcf0c4f3c00c0c3c33f3f31
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf0e3338fce00c83f2fc37ccdff34c0e
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 732711457
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0d03c7cf1ffc4ffcf0c4f3c00c0c3c33f3f31
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf0e3338fce0038c0eff340320fc830e
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 742311457
noncomputable def c1301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c1301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7ffc33f3cfc3ff3c31
noncomputable def c1301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1301tll c1301tlr
noncomputable def c1301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eff343320fc83cdfc34ccdf334fcd
noncomputable def c1301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ffbffe03cccfe0cf8f3efcfbcfe
noncomputable def c1301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1301trl c1301trr
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1301t⟩
theorem c1301tll_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tll.values = true := by
  decide +kernel
theorem c1301tlr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tlr.values = true := by
  decide +kernel
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1301tll c1301tlr (by decide +kernel) c1301tll_closed c1301tlr_closed
theorem c1301trl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301trl.values = true := by
  decide +kernel
theorem c1301trr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301trr.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1301trl c1301trr (by decide +kernel) c1301trl_closed c1301trr_closed
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 758311457
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c43f13034cfc00c00f003f0ffc
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3e3cf83f2fc37ccdff3403e
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 761511457
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0d03c7cf1ffc4ffcf0c4f3c00c0c3c33f3f31
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe0cc83f2f3343cdff34c3e
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 764711457
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccc3eff343f23cfbc0dfc34ffc00c0cfc03c7ccd
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 3267119457
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d03340f1c3c73f133f0ffc00c0cf03fc3031
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3303cf0f0fc8ff20f37fcd33c8333
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 9667119457
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034ffc03c400d33c0ff000c0c303cc0cfc
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c3330fccc0fff343f20337ccd0f34033
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 12227119457
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34ffc03c7c0d33c0ff000c0c303cc0cfc
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c3f3003cc0f0fc8033f3343cdff34333
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 14787119457
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cfc3ff00f1f3c0ff000c3c3033c3ff0
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3f330fc33fff343f2f3343cd3f34333
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 21187119457
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c43f13034cfc00c00f003f0ffc
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fc3f2fc37ccdff343f3
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 22467119457
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc340f1f034cfc00c0cf03fc0ffc
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3f330fc3f2f3343cdff34333
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 25027119457
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f3ff343f230ffc0dfc34ffc00c0cfc03c7ccd
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 726335457
noncomputable def c1312tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ff0f0f3f3000c3c300cc3cf0
noncomputable def c1312tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c1312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1312tll c1312tlr
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfceff3bcce0fc8cce0f38ffd33f7cfdf0f7cf13fc7ff1fcf7ffd
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1312t⟩
theorem c1312tll_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tll.values = true := by
  decide +kernel
theorem c1312tlr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tlr.values = true := by
  decide +kernel
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1312tll c1312tlr (by decide +kernel) c1312tll_closed c1312tlr_closed
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 729535457
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c4ffc33f3cfcfff0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3383f3fff43f2333bcfd0ff7f3d0cf4f3d33f4ffd
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 732735457
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c7cf1ffc7c31f3f0ffcfff3f31
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1314tll c1314tlr
noncomputable def c1314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0fc800e303bffd33f7cfd3ff4032
noncomputable def c1314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffce03cfcce3c3bf0e3338fce
noncomputable def c1314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1314trl c1314trr
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314trl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314trl.values = true := by
  decide +kernel
theorem c1314trr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314trr.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1314trl c1314trr (by decide +kernel) c1314trl_closed c1314trr_closed
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 758335457
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfef3f8ffdf0f4cfdf3f7ffd
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 761535457
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c4cfc00c3c30f0f3cfc
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfef3f8ffd33f7cfd0ff7ffd
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 764735457
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfef3f7ffd0fcbcfe
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 726343457
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f0c7f3103c7f3c33f033c00c03303cf0ffc
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3f3383ce3f3bffd0fcbf3dffc7c3df3f4cce
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 729543457
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c3d33c7cf13fc4331fcc4ffc00c0cfcf0c40f1
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3f3383ce3f380f20fcbcfd3cf7f3dfff4cce
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 732743457
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f7ffdf0f7cf1ffc7f3dfcc4ffcf0c4f3c00c0c3c33f00f1
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccfce333bcceff3830e3c38c0e0fc800ef03bf0e
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 758343457
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfef3fbffdf3f4ffd0fcbc3df0c40f13ff003033f03fcfff0cfd
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 761543457
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfefff43fd3ff43f233f40f1f0f4ffc00c0cfcf0c7cfd
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 764743457
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffef3f83f233f83fef3f40f1f0f4ffc00c0cfcf0c7ffd
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 716751457
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03200fc800f13c3f700320cff0f031000c3303cfc0f3f031
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f303fccc0f3f03ccf0f3cc338f0cef003bf00e0c33bf0ce
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 719951457
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03303fcff00e00fcb300e300ccc0fdf03f433fc000c33030003c4f0fd
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 726351457
noncomputable def c1326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0fff00f3c0fcf0ff3c3f0f0333c000c00f303c0f0f33c
noncomputable def c1326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc7fcf10cfc4f3f1fc3c40cf1ffcc400f13c3c4fcf1
noncomputable def c1326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1326tll c1326tlr
noncomputable def c1326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33803f2fc03bff0e3f3f4f3fd3ffc7fff13c3f4fffd
noncomputable def c1326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3fce3ff3bffce3cf3bf3ce3f33bfcce0cf380fce
noncomputable def c1326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1326trl c1326trr
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1326t⟩
theorem c1326tll_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tll.values = true := by
  decide +kernel
theorem c1326tlr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tlr.values = true := by
  decide +kernel
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1326tll c1326tlr (by decide +kernel) c1326tll_closed c1326tlr_closed
theorem c1326trl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326trl.values = true := by
  decide +kernel
theorem c1326trr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326trr.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1326trl c1326trr (by decide +kernel) c1326trl_closed c1326trr_closed
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 732751457
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc80c32003c4f0fd3f3f4f0313f0c43c3c000c0303c0cff0f331
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0ff3fcc3830ce0f338fc0eff038f00e00038300efc038030e
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 742351457
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3fc3f403f2fc0f800f1000c3f0300cff0f0fd
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 751951457
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc03f2fc0fbf033003c4f0fd000c3f0300cff3f0fd
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 761551457
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff300fcbf03e003c400300cff0f0fd
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 764751457
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8fffd00fc80ff2003c4f0fd000c033fc0fff0f3fd
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30fff8fffeffffbf3fefc3f833fe3cff80ffe
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 3267159457
noncomputable def c1332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c7cfc00c3c3033f0ffc
noncomputable def c1332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20ff73fdfff4cfdf0f40fdc3f7cfd
noncomputable def c1332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1332tll c1332tlr
noncomputable def c1332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f0cc3f3cfcfff20fcb3f23fc8c33
noncomputable def c1332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf303fc0f333c3cf
noncomputable def c1332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1332trl c1332trr
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1332t⟩
theorem c1332tll_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tll.values = true := by
  decide +kernel
theorem c1332tlr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tlr.values = true := by
  decide +kernel
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1332tll c1332tlr (by decide +kernel) c1332tll_closed c1332tlr_closed
theorem c1332trl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332trl.values = true := by
  decide +kernel
theorem c1332trr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332trr.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1332trl c1332trr (by decide +kernel) c1332trl_closed c1332trr_closed
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 5827159457
noncomputable def c1333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c4cfc00c0c30f0c3cfc
noncomputable def c1333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcbcfd03f70fd33f7ffd
noncomputable def c1333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1333tll c1333tlr
noncomputable def c1333trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcfff3003c3f300cf033f0cf3f3
noncomputable def c1333trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccff03c0cfc33c3cf
noncomputable def c1333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1333trl c1333trr
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1333t⟩
theorem c1333tll_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tll.values = true := by
  decide +kernel
theorem c1333tlr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tlr.values = true := by
  decide +kernel
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1333tll c1333tlr (by decide +kernel) c1333tll_closed c1333tlr_closed
theorem c1333trl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333trl.values = true := by
  decide +kernel
theorem c1333trr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333trr.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1333trl c1333trr (by decide +kernel) c1333trl_closed c1333trr_closed
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 9667159457
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcff00ffc3f403f2fc0ccf03dfc0f433fc000c3f030003c4f0fd
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 12227159457
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03c000f000cc0ff30c03c00fd3c3f433fc000c03030003c403f2
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 14787159457
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03ffc3f403f203fcc00f1000c3f0300cff0f0fd
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 18627159457
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcfff0cfffd0fc83f333f40f1f0f4cfc00c3c303ff3cfd
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 21187159457
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7ffc03c7cfc00c3c3033f0ffc
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc33f3f7ffd0fc83f3
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 22467159457
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc33fff43f20fcfcfdf0f4cfd3ff0030f0c0cfc03c4ffd
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 25027159457
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 707175457
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f7ffd0fc80f100c0cfc3ff3c3d
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 707183457
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20fccffdf3f43fdfff43f1f0f4ffc00c0cfc03c4cfd
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 726391457
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4cfc00c03300cf0ffc
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce3f383f2fcf7cfdfff4cce
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 729591457
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fcbffd03c8ccefcf7c3d0cf4ffc00c0cfc03c7cfd
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 732791457
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7f3103c7cf133f0ffc00c0c3c3cf3c31
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f300c83f2fcf7cfdfff430e
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 758391457
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f10fc43fc00c03f033f0ffc
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff83f2f3f4ffdfff4cfe
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 761591457
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f3fff43f233fbc3df3f4ffc00c0cfc03c43fd
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 764791457
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30fc8cfe0ffbc3df3f4ffc00c0cfc03c7ffd
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 5827199457
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfcbcfd03f70fdfff70f1fff00f1f3f003030c0cfc3ff3c3d
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03fff3003f3f300cc3f33fcc0cf
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 12227199457
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf40f1f0f4cfc00c0c303cc0ffc
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033f3f7ffd0fc83f3
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 16067199457
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffd0fc83f303c7c3d00c0cfc3ff3cfd
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 18627199457
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 21187199457
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f10fc43fc00c03f033f0ffc
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f2f3f4ffdfff43f3
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 22467199457
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43f20fcfc3df3f4ffc00c0cfc03c43fd
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 25027199457
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1356M : Machine 4 := unpackMachine4 9670247477
noncomputable def c1356tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x92c760b39eb40024b000e48f950000201cea8568400008397b295a1000012001851e1c00000000000180048f1800000160c8d2530000007870000130611b1e1c
noncomputable def c1356tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x27c67c8e2c263442d3e35472f64c1048f481cec16708123d2397b059c20b4f8c0039d93049f19f000e61daf23496d15acca6e48d25b0747529b90b4f8d31cbd9304
noncomputable def c1356tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 161419378269876) c1356tlll c1356tllr
noncomputable def c1356tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x27c692003985e9900004b97b2909640091e760b35a9100247bd82cd6a4400000f60c236410000000000c28040091e003922a31000001d8308d904000121cea84259
noncomputable def c1356tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x24780000c605800000001850e020000041846c380878c16000000e029f1a4b58b0a8b64b4f8d15acc72f92d3e3074751cbe64a61e000000e02
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 179133709511992025) c1356tlrl c1356tlrr
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 179132217010840388) c1356tll c1356tlr
noncomputable def c1356trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x10560039d82a2002479d830921b80091ef60c2486e9f1a480001d31d84963e000073a4a000003d94848098000121c9152c3e00004c166b4b0fa33e76000074662
noncomputable def c1356trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0xb4f8d161517d26125a7b598e5ec684969e8ea397b1a2d3e30730bdf49a33e621d1c56b0a125a7b97b06333a7c692d66396cf69f1a4a3a8e5b3da33e6315ac56b0a
noncomputable def c1356trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 20664091857226958) c1356trll c1356trlr
noncomputable def c1356trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x92c0039d507f0000042361c480c48f1800007242f8d25300001cc0fe4b6a6003a38b5200415d472f60caa4b6a68e2b58b3292da9b58ad62cc8000000c2871203
noncomputable def c1356trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x8d25b456b16153c0092d51cbd953f8d25b074716153e7c67c003a3a8ef00008397b0612be7c67c8e2b598c79f19f358ad6631c0092d31cbd953f
noncomputable def c1356trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 2206787011759) c1356trrl c1356trrr
noncomputable def c1356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 287466938270506) c1356trl c1356trr
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 31476228134) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 29 3 7 0x1d1d48ad66397b2a2b58a1d1c56b161238b09ec184760c272f60873b06a397b31cbd4751cb598e5ac56a8e2b57b0599d82cc39d50003a3001cec1846c0073000392000038006140000600000), (unpackWindows 12 3 7 0x125a7cf8d24b4f8d3e33e8d25b4692980092c0001000247891e300001200000), c1356t⟩
theorem c1356tlll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlll.values = true := by
  decide +kernel
theorem c1356tllr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tllr.values = true := by
  decide +kernel
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 161419378269876) c1356tlll c1356tllr (by decide +kernel) c1356tlll_closed c1356tllr_closed
theorem c1356tlrl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlrl.values = true := by
  decide +kernel
theorem c1356tlrr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlrr.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 179133709511992025) c1356tlrl c1356tlrr (by decide +kernel) c1356tlrl_closed c1356tlrr_closed
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 179132217010840388) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356trll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trll.values = true := by
  decide +kernel
theorem c1356trlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trlr.values = true := by
  decide +kernel
theorem c1356trl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 20664091857226958) c1356trll c1356trlr (by decide +kernel) c1356trll_closed c1356trlr_closed
theorem c1356trrl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trrl.values = true := by
  decide +kernel
theorem c1356trrr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trrr.values = true := by
  decide +kernel
theorem c1356trr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 2206787011759) c1356trrl c1356trrr (by decide +kernel) c1356trrl_closed c1356trrr_closed
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 287466938270506) c1356trl c1356trr (by decide +kernel) c1356trl_closed c1356trr_closed
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 31476228134) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 22470247477
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fcfcff3c3fc0cff333fc00ff303fc000c0c03cf00f0c3fc
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc803f2c0fc8c3f23cfc7f3f1c03c433f1ccfc73032
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3bcfce0ff3b3fce03f3b0fcecc338f0cefc338cfce
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fcfff3fffccc0fff3fcc3ff303fcf0ff333fcf3ff3
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 713543477
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f403f2c03c4003dc00f43031cc0c733fc000c033fcfcff000f1
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff3f0338f0cef0fc800cec033bf0ce
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 713575477
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0fdf00f4c0fd003c40ffc0fff00ff13ffc00ff00ffc033f0000c0f0f03cfc033fc
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380ff33cf38f0ce0cf383fce00fcbcffd0fff40ffdf0ff433fd33ff40ff2
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 713583477
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f403fdf00f43ff13ffc4c0fd3cfc4f0f10cfc43ffc000c033fc003c40ff1
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce03fcc0fce0cf38f3ce0ff3803f203fc8cffdf0ff40ffdf3ff4f0ce
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 21196647477
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f1c00c8f03230ff3c3fc000c3303c00ff033fc
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fff03cc0ff30c3fcf0cef003830cecc338c0f3
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 1999847477
noncomputable def c1362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc003c433fcccff0f3fcc0ff0c3fc000c3003000ff3c3fc
noncomputable def c1362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc833f2ccfc8f3f2c0fc8c3f2303c7c0f100fcbc3f2
noncomputable def c1362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1362tll c1362tlr
noncomputable def c1362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcfcff30ffcf3ff303fcf0ff3cc338f0cefc338cff3
noncomputable def c1362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3003fc00f03f3fcfcf
noncomputable def c1362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1362trl c1362trr
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1362t⟩
theorem c1362tll_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tll.values = true := by
  decide +kernel
theorem c1362tlr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tlr.values = true := by
  decide +kernel
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1362tll c1362tlr (by decide +kernel) c1362tll_closed c1362tlr_closed
theorem c1362trl_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362trl.values = true := by
  decide +kernel
theorem c1362trr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362trr.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1362trl c1362trr (by decide +kernel) c1362trl_closed c1362trr_closed
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 10959847477
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003c30cf3c33800f303fccf03200fc833fc000c0303c003c4030e
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 16079847477
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc800cec03c403f2c0fc83031cc0c733fc000c033fcfcff000f1
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003ff00fcfff3fffcc003f03fcf0ff3f0338f0cefc33bcff3
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 22479847477
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33833ce00fc83ff13ffc40ff23cfc4f0f10cfc43ffc000c033fc003c40ff1
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffff3fffc3ff00ffcc3ff03fffc03f303fcffce03f383fce03fcfc0ff
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 23759847477
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ce3cf38f3f203fc8fff2003c4f0f2000c033fc0fff003f2
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc33ff03fffcffff03fc03ff3ff380ff3f00ffc3ff
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 25039847477
noncomputable def c1367tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8d720000e0b35c80003824e6adbb73d2b9ab6edcf40000000ca04004b6edcdc4e6a03b73d131a8000cac00000000600004806589cae6a0003332b9a80edcf4
noncomputable def c1367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b9d000099f0000dbb6e9c0000ca7483000176dd20d317000058fcd7276df4d809cddb7d360262000dc5b35c8007d36027276df4db35cddb7d36
noncomputable def c1367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1367tll c1367tlr
noncomputable def c1367trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c6a001db9d39a80076e7ae7403b7b7d39d36ededfae74dbb7b7c09cb6edbd7cd72dbb6f5c09c80edbd7001276ddb1c09880edbd7cd7203b6f5d39d00ededf
noncomputable def c1367trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9cddbdaebcd7376f6baf35c8013aeb027276f6baf35c9dbdaeb001376ddb9d39addb76e7001276ddb9d39a9db76e7ae6a76ddb9eb9addb76e7
noncomputable def c1367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996410808039) c1367trl c1367trr
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40936454843) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbb6e76ddb7680ed000e01940018000), (unpackWindows 8 3 5 0xcd7204e6b9aa7354c6a04c40048000), c1367t⟩
theorem c1367tll_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tll.values = true := by
  decide +kernel
theorem c1367tlr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tlr.values = true := by
  decide +kernel
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1367tll c1367tlr (by decide +kernel) c1367tll_closed c1367tlr_closed
theorem c1367trl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367trl.values = true := by
  decide +kernel
theorem c1367trr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367trr.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996410808039) c1367trl c1367trr (by decide +kernel) c1367trl_closed c1367trr_closed
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40936454843) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 8406247477
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8ffc03c7c320cf0f3c00c033030f0cfc
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3ffce0fccccff03bf0e0fc8ff2ffcbcce
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 10966247477
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c7c32fcc8cfc00c0c3c3cf0ffc
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfff383f3333ff0effcbc0e0c3bcce
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 21206247477
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf23ff00f10fc4f3c33f0c3c00c03f00cf03fc
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfffff383f333fcccef33bff20fc8ff2f038fce
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 23766247477
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f1f0cbf323cf0cfc00c033030f0ffc
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffff383f333ffcceffcbc0efc383ce
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 729455477
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4ffc0cc40f1c3c33f000c3030ccc0cfc
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcce0f3bfce0fcbc0e3034f0d03cbf0e
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 729503477
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcef0380f20fcbf0e30340f10034ffc00c0cfc00c4f0d
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 729511477
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcef0383f2003bf0e3c340f13034ffc00c0cfc00c40f2
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 729543477
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c3d33c7cf13fc4331fcc4ffc00c0cfcf0c40f1
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fcfcce0f38fcef03bf0e3cf40f20fc8cce
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 729575477
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c43f100f4cfc00c00f003f0ffc
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcceff38f0e0fc8c0ef03bf0e
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 729583477
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3fc383f2f03bcce3cf43f130f4ffc00c0cfc03c40fd
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 729591477
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcefc383f2f0380ce3cf40f130f4ffc00c0cfc0cc40f2
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 8412647477
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2fcc8032f0c8cf23ff0f3c33f0c3c00c03300cf00f1
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c3f3ff380f3333cf0efc38c0effc800ef03bcce
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 21212647477
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2ffcbf3200cbc32f3c83fc3ff0f3c00c0c3c33f00f1
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc0f33f3bfce0fcff0e333830e303bc0e3c3bcce
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 8415847477
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc80f130c8cfc00c033000f0ffc
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3ffcef03bf0ef3383f3
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 21215847477
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03c43f10fc8cfc00c00f003f0ffc
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fffce3c3bf0ef3383f3
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 2022247477
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c803f20c0c800f1c03c73032ccff3f03c0cff3003c000c0003cf00f3f3fc
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33f00cffffcc00cff033f0ff3f3fcff0fef0fc8f0fe03fccfff3
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 8422247477
noncomputable def c1384tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x99e72eac40012e196670000672eba4026603bab11338e72e58c00000000600000672e1804ce20001630004806599c
noncomputable def c1384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x267970e25800038653820266000e25a715800038200139cb9b3000000032810001970ca040000065382
noncomputable def c1384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1240655564) c1384tll c1384tlr
noncomputable def c1384trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4ceb9ce72ea715e739cba025b9ce72e933a9f39cba025a03e72ea7159f39cba025a7ce72e800b9f39cba
noncomputable def c1384trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19ce5d7c09980f975702679ce5d5c0049f397370000329d20d338800772f4ce39ce5cbc004e739737
noncomputable def c1384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3195247802) c1384trl c1384trr
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321373564090) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x339c9f3901f39cb8003b86500cb970c0018000), (unpackWindows 4 3 5 0x26699c40048000), c1384t⟩
theorem c1384tll_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tll.values = true := by
  decide +kernel
theorem c1384tlr_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tlr.values = true := by
  decide +kernel
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1240655564) c1384tll c1384tlr (by decide +kernel) c1384tll_closed c1384tlr_closed
theorem c1384trl_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384trl.values = true := by
  decide +kernel
theorem c1384trr_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384trr.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3195247802) c1384trl c1384trr (by decide +kernel) c1384trl_closed c1384trr_closed
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321373564090) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 14822247477
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fcf0fe03fccf0ff003c7f032000c3f03c0cff003f2
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 21222247477
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff0fe00fc8f0fe03fcff3fc003c433fc000c3f03c3cff3f032
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 25062247477
noncomputable def c1387tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4b66dbd4cdf203b6f3137cb66dbcccdf2d9b6f30004806589c00000000601317800058ccdf2000227137c80edbcc
noncomputable def c1387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26f36cf2d809b9db3cb6be6e76cf2d809880037968bd60000e0af98800038200000194e0af9b8007cb6
noncomputable def c1387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1387tll c1387tlr
noncomputable def c1387trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49db36df4df2001db1f37c80076c7001276cdb1d31780076af0000329d20c0004db54830000d9b6a9c09880ed9bf
noncomputable def c1387trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6ed9b679ef9b80ed9e7026ed9b679f37ccdb36dfcdf276cdb7c004cdb36df4df336cdb7c09b80ed9e7
noncomputable def c1387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1339121415903) c1387trl c1387trr
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638596790) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b6676cdb3680ed000e01940018000), (unpackWindows 8 3 5 0xcdf29be6f9b8137026298bc0048000), c1387t⟩
theorem c1387tll_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tll.values = true := by
  decide +kernel
theorem c1387tlr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tlr.values = true := by
  decide +kernel
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1387tll c1387tlr (by decide +kernel) c1387tll_closed c1387tlr_closed
theorem c1387trl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387trl.values = true := by
  decide +kernel
theorem c1387trr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387trr.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1339121415903) c1387trl c1387trr (by decide +kernel) c1387trl_closed c1387trr_closed
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638596790) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 745503477
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df3c7ff10037c31fcc4ffc00c0cfc00c40f1
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f333fbcfe3ff83f2f0fbfcdfc37ccd03cbf3e
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 745511477
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ff1f037ccdf0c40f100c0cfc3ff3cf1
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 745543477
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f333f83f2f0fbcfef3f40f1f0f4ffc00c0cfcf0c7ffd
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 745575477
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcfefffbc3efff43f233fbc3df0c40f13ff003033f3cfcfff3cfd
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 745583477
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0cfc3ff00f1
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcfefffbc3e3ff7ffd0fc8cfe
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 745591477
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffe33f83f2f0fbcfef3f40f1f0f4ffc00c0cfcf0c7ffd
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 8428647477
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203c7c32fccbf3c33f033c00c03303cf0ffc
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fcfefffbc3e3fcbff2fcf83f3
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 21228647477
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc3f333fcffe33fbcfefff83f203c7c323ff003033f03fcfff3c3e
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 2031847477
noncomputable def c1396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff033fcccff3003c000c3c030000f3c03c
noncomputable def c1396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc803f2c0fc83032c03c4f0f1fc3c73032
noncomputable def c1396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1396tll c1396tlr
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33fc0cf3c33c00cffffcff00fc033fcff303fcf0ff33cffbf0fe0cffb33fefcff8fff3
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1396t⟩
theorem c1396tll_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tll.values = true := by
  decide +kernel
theorem c1396tlr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tlr.values = true := by
  decide +kernel
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1396tll c1396tlr (by decide +kernel) c1396tll_closed c1396tlr_closed
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 8431847477
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0fff00f3c0fcf0ff3c3f0f0333c000c00f303c0f0f33c
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcbfcf200fc833f23c3cbf0f2033c7f032ffcc8fcf2
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3cfffe03fcff00f3c3f8fcfe0ffc8fff2fffc8f3fe
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cffc33cfccfff33ff3cf
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61647) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61647) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 16111847477
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3c3fbf0fe03fcc00f1000c033fcfc0c403f2
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 23791847477
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3f03f3c3f80ff3003c400300cff003f2
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 25071847477
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff33c3f8f3fe3fff800f1000c033fc0fff003f2
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 758247477
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0fbcfefff80f100c0cfc3ff03f2
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 761463477
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c400313cff3f3fcc00c7f0fc0cff330fc000c030fc3c3f333fc
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd003cb33cdfc33433cd3cf3430cdcc334c0cd30037c00df0334f0cd
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1402tll c1402tlr
noncomputable def c1402trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f330fcff0fefc0f8f0fe00fccc3f2f0fc803f2303cbc0f2c0fc8f03e
noncomputable def c1402trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccf3f30cfcf33f3fcfcccff3
noncomputable def c1402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1402trl c1402trr
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402trl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trl.values = true := by
  decide +kernel
theorem c1402trr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trr.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1402trl c1402trr (by decide +kernel) c1402trl_closed c1402trr_closed
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 761471477
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ff133340f100c0cfc3ff0cf1
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fefffbcfec0fbc3ec3f83fe
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 761503477
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f3fbffef0f80f20fcbf3e33340f10c34ffc00c0cfc00c4fcd
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 761511477
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcff3ef0f833ef3f8ccd3f34ffc00c0cfc03c43f2
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 761543477
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c0cfc3ff00f1
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcfefffbc3e3ff7ffd0fc8cfe
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 761551477
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3f2f0fbcfe03c4cfd00c0cfc3ff0ffd
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 761575477
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc43fc00c03f033f0ffc
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff8cfe3ff43f2f0fbcfe
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 761583477
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfc3e3ff43f2f3f83f133f4ffc00c0cfc03c43fd
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 761591477
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfcfe0fcbc3e0ff83f133f4ffc00c0cfc03c4ffd
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 764647477
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f3f3f83fe3ff83f2f0f8ffc00c0cfc03c4cfe
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 8447847477
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f133c8cfc00c03300cf0ffc
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fffef0fbf3ef3f83f3
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 21247847477
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc43fc00c03f033f0ffc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 1987055497
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccf0cfcc33403f2cc0cc33fc003c4c03c000c0f030f00f030cd
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 1987079497
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff0f3fc30ff3c3fc0cff3c03c00ff0f030000c30030300f303fc
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cfc803f2c0fc8c3f2f03c430cd003c700f1303c730cd
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffccc00f0ffcf3ff33ffcf0ff333fcf30333cfcbf3f203fcfcff3
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3fcfcf0ff3f3fcf03f3f0fcfcc33cf0cffc33ccfcf
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 1987095497
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33c0cff3333cf0cf0333c3ccf0f03cfc0f3f030000c0f030f00f0033c
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33c33cf0f30c3cf30f3fc3cc03f2cc0ccf0cd0c33730cdfc337f033
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 1987135497
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7f03c0cff3c03c000c0f030fc0c0f03c
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33ff03303fcc03f2cc3f4f0fdfc3f73033
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 1987175497
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c3fcf0ff3c03c000c0f030300f003fc
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c30cfcc33f30330c3f730fd00fc80ff3
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 3267055497
noncomputable def c1419tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff303c00c3c3000f00fc
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf33700dc0c40f1c3c40cd
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1419tll c1419tlr
noncomputable def c1419trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffc8c330fcf3f233cbcf20fc8ff2
noncomputable def c1419trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfffccc0ff03fccf
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1419t⟩
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tll.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tlr.values = true := by
  decide +kernel
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419trl.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419trr.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 3267095497
noncomputable def c1420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cffc3c3c0cf0f30fcc3c3000c0c300cc3cf0
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d03370f1cfc700dc0c7331f3f0ffcfff00f1
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1420tll c1420tlr
noncomputable def c1420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcbc33f3c83f23fc8fcdff343cd3337ccdcf34cf2
noncomputable def c1420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0ff33c3cf3fcfff333cfcf30fcfc0f
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1420t⟩
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tll.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tlr.values = true := by
  decide +kernel
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trl.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trr.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 3267151497
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c803f2c00f7c03d0c0c800f1c03c733fc000c033fcfcff0003d
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c00cfc033fc0cff3fccfff3f0fc80ff3c3fcffff3
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 3267175497
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd0fc703dc0c4ffcfff00f133f0ff0ffc3cf000c0cf00fc03fc
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf0fc8cf2f3c8ffd0ff73fdfff43f3
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 3267191497
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdc0c40f100c0cfc3ff303d
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcfffc83f3f3c83f23fcbc0f
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 4588647497
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc8003ecc0c803f2c0fc800f1c03c733fc000c033fcfcff03032
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c00cfc033fc0cff3fccfff3f00f80ff3c3fcffff3
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 4604647497
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03e303f83ff23cfc80ff23ffc8f0f200fc83ffc000c033fc003c433f2
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf3ff3cf3cf3c33c33cf03f3ccffef3ffbc3fe00ff8c3fe03ff80ff3
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 5827183497
noncomputable def c1426tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f100fc703f1003c4fffcffff300f10fff0f3fcfcff033fc000c03030ccff33ffc
noncomputable def c1426tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333ffcbfff20ffc8cff2f3fcb3ff203fc8c3f2f0fc803f2003f700fdc0fcb0ff2
noncomputable def c1426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1426tll c1426tlr
noncomputable def c1426trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cfc033fc0cff003c000fc003c00cf3ffcc3ff3cffcccff303fcf0ff3f3fcffff3
noncomputable def c1426trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcf0ff3ccfcff3f3f3fcf03f3cf3cffcf3cc3cf00f3f03cff0f3f0fcf
noncomputable def c1426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258255) c1426trl c1426trr
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1426t⟩
theorem c1426tll_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tll.values = true := by
  decide +kernel
theorem c1426tlr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tlr.values = true := by
  decide +kernel
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1426tll c1426tlr (by decide +kernel) c1426tll_closed c1426tlr_closed
theorem c1426trl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426trl.values = true := by
  decide +kernel
theorem c1426trr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426trr.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258255) c1426trl c1426trr (by decide +kernel) c1426trl_closed c1426trr_closed
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 5827191497
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fcbff20fc80fdc3f73f203c4ffcfff0cfc00c0c30f3f30f1
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3f0cff33f3cff03c00fc03cff30fcf3f3ffcc0cf
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 8387063497
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003433fcc00c400f1fc0f0333c000c3f0303c0f3f0fc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33ff3f303fcff00ffc0ccf0f3fc337c0f200fc8f3f3
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 8387079497
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff3c3c3cf3c3000c0c3030f3f3c
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf003f00ff03fcf30fcc3f23337ccdf0cfff3
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 8387095497
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff033c3cf0c3c00c3c30f0f3f3c
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cff3ffcfc0f33cfcf3f3343f2f0cc3f3
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 8387103497
noncomputable def c1431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034031f3f0ffcfff00f1
noncomputable def c1431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1431tll c1431tlr
noncomputable def c1431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbfcd03cbccd3c37f0d3334fcd
noncomputable def c1431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3fccfcf30fcfc0f
noncomputable def c1431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1431trl c1431trr
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1431t⟩
theorem c1431tll_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tll.values = true := by
  decide +kernel
theorem c1431tlr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tlr.values = true := by
  decide +kernel
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1431tll c1431tlr (by decide +kernel) c1431tll_closed c1431tlr_closed
theorem c1431trl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431trl.values = true := by
  decide +kernel
theorem c1431trr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431trr.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1431trl c1431trr (by decide +kernel) c1431trl_closed c1431trr_closed
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 8387119497
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3337ffc03c7cfcfcf0cfc3ff3c3c00f0c3cf3c0030f0c3f30ffc0f3c
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30fffcfc0f3c3fcf33ccff3330ccfcdff343f2f0cc3f3
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 8387175497
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c43fc33f3cfc3ff033c3cf0c3c00c3c30f0f3f3c
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccfffcfc0ff33fcf30fcfc33f3f43f233ccff3
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 8387183497
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f1f3f0ffcfff0f3cfcf0c3c00c3c30f0f0cfc
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf0fcfff3f03c3f2f0ccffdf3f43fdfff7cf3
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 8387199497
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c7cfc3cf3f3c33f0ffc
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1435tll c1435tlr
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3ff0fffcfc0ff33c3f333cfcf3f0ccffdfff43f2fcccff3
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 9667063497
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340f1c3c73f1c0c433100c0cfc3ff3331
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0ff33c3cf3fc83f303c8cf20fcbc0f
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 9667095497
noncomputable def c1437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c4c0df034ffcfcf0cfcf3f3ffc
noncomputable def c1437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1437tll c1437tlr
noncomputable def c1437trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333ccffcd3337ccd3f343f2
noncomputable def c1437trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3f3cc3f33fcfc0f
noncomputable def c1437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1437trl c1437trr
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1437t⟩
theorem c1437tll_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tll.values = true := by
  decide +kernel
theorem c1437tlr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tlr.values = true := by
  decide +kernel
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1437tll c1437tlr (by decide +kernel) c1437tll_closed c1437tlr_closed
theorem c1437trl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437trl.values = true := by
  decide +kernel
theorem c1437trr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437trr.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1437trl c1437trr (by decide +kernel) c1437trl_closed c1437trr_closed
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1438M : Machine 4 := unpackMachine4 9667103497
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0fcc0f20fcbc0f30340f10034ffc00c0cfc00c4f0d
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 9667119497
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf003c3f20fcfc0f3c340f13034ffc00c0cfc00c40f2
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 9667151497
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf23cf7c32fcc80f130f4ffc00c0cfc0cc433d
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf0fcfc0f0fc8ff2ffcbf0f
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 9667175497
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c43f100f4cfc00c00f003f0ffc
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fc83f3303cf0f
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 9667183497
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03c3f20fcff0f3cf43f130f4ffc00c0cfc03c40fd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 9667199497
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf033fccff03c3f20fcff0f3cf40f130f4ffc00c0cfc0cc40f2
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 10950247497
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf10fc4ffc33f03fc03c43f0cfc00f000c3030c3c00fc
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf303fc0ff33cf0e0f38c0e0fc800e0c383f3
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 10953447497
noncomputable def c1445tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c403f1f00c400f1303c7f3fc0fff3f0fc000c03f3c0cff3fffc
noncomputable def c1445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc80ff200fc833f23cfc80f323c3c8cff1f0fc40ff1f3fc7f0f2
noncomputable def c1445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1445tll c1445tlr
noncomputable def c1445trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc380cf303c383f0e3fc38330e3cc38f00e3ffcbfff2fc03bf30e
noncomputable def c1445trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcffcf3c0fcf0ff3ff0cf0cf3ff00f03fccfff33c33cf3cf
noncomputable def c1445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1445trl c1445trr
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1445t⟩
theorem c1445tll_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tll.values = true := by
  decide +kernel
theorem c1445tlr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tlr.values = true := by
  decide +kernel
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1445tll c1445tlr (by decide +kernel) c1445tll_closed c1445tlr_closed
theorem c1445trl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445trl.values = true := by
  decide +kernel
theorem c1445trr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445trr.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1445trl c1445trr (by decide +kernel) c1445trl_closed c1445trr_closed
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 10988647497
noncomputable def c1446tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccbfffc003c7f0320cff3f3fc000c03f3cfc3f03ffc
noncomputable def c1446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8fff2fffc8f03e3cfcbf3f2fc3c803f20cfc83ff2
noncomputable def c1446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1446tll c1446tlr
noncomputable def c1446trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcc0cf33cfcc0ff30fcf8ff3e3ccfbf33e03cfbff3e
noncomputable def c1446trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf03f3c3fcf3ff3cf3cf3c33ff0cf0cf3ff3cf
noncomputable def c1446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c1446trl c1446trr
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1446t⟩
theorem c1446tll_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tll.values = true := by
  decide +kernel
theorem c1446tlr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tlr.values = true := by
  decide +kernel
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1446tll c1446tlr (by decide +kernel) c1446tll_closed c1446tlr_closed
theorem c1446trl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446trl.values = true := by
  decide +kernel
theorem c1446trr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446trr.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c1446trl c1446trr (by decide +kernel) c1446trl_closed c1446trr_closed
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 10998247497
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03c43f10fc8cfc00c00f003f0ffc
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f3cf83f3303cf0f
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 11004647497
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f03f83f3fc3c3f230f8ffc00c0cfc03c4f3e
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 12227095497
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ff00f10334f3000c0c300cc0cfc
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fcc00f303cf0f
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 12227103497
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20cc40f10334cfc00c0c303cc0ffc
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc3f3003fc0f
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 12227175497
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00f10fc43f000c0c303cc0cfc
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc3f3003fc0f
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 12227183497
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f103f4cfc00c0c303cc0ffc
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fcc00f303cf0f
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 12227191497
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f103f4cfc00c0c303cc0ffc
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fcc00f303cf0f
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 14787095497
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c4cfcf3f0ffc0cf0f3c00c3c30f0f3f3c
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff3ffcfc3f33cfcf3f3343f2f0cc3f3
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 14787103497
noncomputable def c1455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c1455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34c0df0340f13ff3ffc00c400d
noncomputable def c1455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1455tll c1455tlr
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3f3cc3f3f0ffc3303c83f23f37f0d3337ccdff37f33
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1455t⟩
theorem c1455tll_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tll.values = true := by
  decide +kernel
theorem c1455tlr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tlr.values = true := by
  decide +kernel
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1455tll c1455tlr (by decide +kernel) c1455tll_closed c1455tlr_closed
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 14787175497
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f3f3f43f2f0cfc3f
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 14787183497
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcfc3ff3fc3f20ff4ffdfff7c33
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 16067095497
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13ccf3f33c0cff3f03c000c3f0303c0f0333c
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fff0f303fcff0333c337f0cd00fc8f0f3
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 16067135497
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccf0fffc3f403f2fc0cc00f1fc0f7f03c000c3f0300cff0f0fd
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 16067151497
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff00fc80ff33c3fff03d000c033fc003c7f032
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 16067183497
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff4f0fdfc3f433fd003c40ff1000c033fc0fff3f03d
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc0ff33c3fcf3ffffff403f203ff43ffd3fff40ff2
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 16067199497
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf0ff00fc80ff3003c400300cff3f03d
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 17350247497
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8f0f1fc3c4f032f03f033fc000c3c030303f000f1
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3ff303f0c3ff30ff3cf3bf3cefc03833ceccf380ff3
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 17375847497
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3383f2ffcbc0e03c7c3200c0cfc3ff3cf2
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f0fccc3ff0fff3f
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 17388647497
noncomputable def c1465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffffe0fcccfff0fbc320fc8ffc00c0cfc03c7cfe
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1465t⟩
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  decide +kernel
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 17398247497
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3fc3f3f3fbffef0fc3f203c7c323ff003033f3cfcfff3c3e
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 17404647497
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f83f2f0f80f100c0cfc3ff3c32
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3fc3f30ff8ffefffbc3f
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 17407847497
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffffe0fcccfff0fbc320fc8ffc00c0cfc03c7cfe
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 18627095497
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c4cfcf3f0ffc0cf0f3c00c3c30f0f3f3c
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff3ffcfc3f33cfcf3f3343f2f0cc3f3
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 18627103497
noncomputable def c1470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c1470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34c0df0340f13ff3ffc00c400d
noncomputable def c1470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1470tll c1470tlr
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3f3cc3f3f0ffc3303c83f23f37f0d3337ccdff37f33
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1470t⟩
theorem c1470tll_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tll.values = true := by
  decide +kernel
theorem c1470tlr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tlr.values = true := by
  decide +kernel
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1470tll c1470tlr (by decide +kernel) c1470tll_closed c1470tlr_closed
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 18627175497
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c43fc00c3c3033f0ffc
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0fcbc330fcccff
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 18627183497
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f43f133f4ffc00c3c3033f00f1
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc333ff7ffd0fc83f3
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 21187047497
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcfc3ff3fc0f100c0cfc3ff03f2
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 22467063497
noncomputable def c1474tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c400313cff3f3fcc00c7f0fc0cff330fc000c030fc3c3f333fc
noncomputable def c1474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd003cb33cdfc33433cd3cf3430cdcc334c0cd30037c00df0334f0cd
noncomputable def c1474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1474tll c1474tlr
noncomputable def c1474trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f33cfcfc3f3c0fccc3f30cfccc3f2f0fc803f2303cbc0f2c0fc803f3
noncomputable def c1474trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0fffffccf03ffc0fc3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c1474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c1474trl c1474trr
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1474t⟩
theorem c1474tll_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tll.values = true := by
  decide +kernel
theorem c1474tlr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tlr.values = true := by
  decide +kernel
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1474tll c1474tlr (by decide +kernel) c1474tll_closed c1474tlr_closed
theorem c1474trl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474trl.values = true := by
  decide +kernel
theorem c1474trr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474trr.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c1474trl c1474trr (by decide +kernel) c1474trl_closed c1474trr_closed
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 22467095497
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccdf3f0ffcfff0f3cfcf3c3c00c3c300cf0cfc
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcfff3f0fccf3f3cc3f23f37fcdf0cc3f3
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 22467103497
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0fcc0f20fcbc3f33340f10c34ffc00c0cfc00c4fcd
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 22467119497
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc33f0fcfc3ffcfcccd3f34ffc00c0cfc03c43f2
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 22467175497
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc43fc00c03f033f0ffc
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f3ff43f20fcccff
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 22467183497
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f33ff43f2f0fc3f133f4ffc00c0cfc03c43fd
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 22467199497
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f0fc83f3f3fc3f133f4ffc00c0cfc03c4ffd
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 23759847497
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33383f23fc80f100c0cfc3ff0cf2
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ffcfff0ff0fcf03ff0ffcff
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 23775847497
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0cfc3f3f0fff3f33380f20fc8ffc00c0cfc03c4fce
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 23788647497
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f83f2f0f80f100c0cfc3ff3c32
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3fc3f30ff8ffefffbc3f
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 23791847497
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffe0fcfc3f03c43f200c0cfc3ff0cfe
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 23798247497
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc43fc00c03f033f0ffc
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffe0fcccff
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 23804647497
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ff83f3f0fc3f233f8ffc00c0cfc03c43fe
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 23807847497
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffffff0fcfc3ff3fc3f233f8ffc00c0cfc03c4ffe
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 25027047497
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20fccffc00c0cfc03c7c3f
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 710343557
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf1cff0cfc0ff00fc00c303cc3f0ffc
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcc3ce333bcce3f38ffdfff7cfdf0f4cfd0ff43f2
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 726343557
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7cf1fcc40f1ffc4cfc3ff0f3c00c033cfcf3c31
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcfcce0fc8cce3f383fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 729543557
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3dffc7cf13fc7c3d03c4331fcc4ffc00c0cfcf0c4cf1
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcc3ce333bcce3f3bffd03c83fd33f7cfd3ff43f2
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 732743557
noncomputable def c1492tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4cfc00c0c3c3cf0ffc
noncomputable def c1492tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3dffc4c3df0f7f3d
noncomputable def c1492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1492tll c1492tlr
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffce03cfccefc38cce3f3830e303bc0e0fc8ffdfff40320038f0e
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1492t⟩
theorem c1492tll_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tll.values = true := by
  decide +kernel
theorem c1492tlr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tlr.values = true := by
  decide +kernel
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1492tll c1492tlr (by decide +kernel) c1492tll_closed c1492tlr_closed
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 758343557
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4ffc00c0cfc0ff3ffc
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbffdf3f43fd3ff43f2
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 761543557
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfefff43fd3ff43f233f40f1f0f4ffc00c0cfcf0c7cfd
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 764743557
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c3100c0cfc3ff00f1
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfefff43f233f83fe
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 710351557
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff33fc3ff30fc00c303c03f0cfc
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce3f383f20fc4ff10ff4cce
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 4559847577
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03cf03f3800f303fcc003200fc833fc000c0303c003c400ce
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 745463577
noncomputable def c1498tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0037000d3003400f1000c70031c03c4f3fc0cff333fc3c3f000300c3f330fcfc3f3f3fc
noncomputable def c1498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc803f2c0fc8c0f2003cb00f2f03c8f3cd0cf3733cd3c337c0cd0c33730cdfc337f3cd
noncomputable def c1498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1498tll c1498tlr
noncomputable def c1498trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffb3ffe3fffbcffec3ff8cffe0fffbf3feccff8f3fef0ff803fec0ff8c3fe0cff80ffe
noncomputable def c1498trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcfcf33f33cfcfc3f3c0fccc3f30cfcc0ff3
noncomputable def c1498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1498trl c1498trr
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1498t⟩
theorem c1498tll_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tll.values = true := by
  decide +kernel
theorem c1498tlr_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tlr.values = true := by
  decide +kernel
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1498tll c1498tlr (by decide +kernel) c1498tll_closed c1498tlr_closed
theorem c1498trl_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498trl.values = true := by
  decide +kernel
theorem c1498trr_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498trr.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1498trl c1498trr (by decide +kernel) c1498trl_closed c1498trr_closed
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 8428647577
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3ef3cbf3203c83f203c4cfc3ff0f3c00c033cfcf3c32
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffff83f3f33fcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 21228647577
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1f0c8ffc00c0cfc0ff3ffc
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffe33fbcfe0ffbffe
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 4591847577
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fecc3fbc03200fc8c0fe0cff000f1000c0f03cfc0f0c032
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00f0cf3c0ff3cc03cf00fcc3ccf0f3fc3f80ffe0c3cff0f3
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 18627095597
noncomputable def c1502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3c0cf3cf000c3c30fcc3ff0
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc33f3cfc3ff00f1
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1502tll c1502tlr
noncomputable def c1502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f3ffcc0f30fcbc33fccfcf3
noncomputable def c1502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1502t⟩
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tll.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tlr.values = true := by
  decide +kernel
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502trl.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502trr.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 18627103597
noncomputable def c1503tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cf000c3c30fcc3ff0
noncomputable def c1503tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dfff003103c4c0d
noncomputable def c1503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1503tll c1503tlr
noncomputable def c1503trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30fcbc33fccffcd3337ccd3f340f2
noncomputable def c1503trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffffcfc3ffcffcff
noncomputable def c1503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1503trl c1503trr
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1503t⟩
theorem c1503tll_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tll.values = true := by
  decide +kernel
theorem c1503tlr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tlr.values = true := by
  decide +kernel
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1503tll c1503tlr (by decide +kernel) c1503tll_closed c1503tlr_closed
theorem c1503trl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503trl.values = true := by
  decide +kernel
theorem c1503trr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503trr.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1503trl c1503trr (by decide +kernel) c1503trl_closed c1503trr_closed
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 18627175597
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfff00f133f43fc00c3c3033f0ffc
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 18627183597
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3ff00f100c3c3033f03f1
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fcbc330fcccff
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 771055237
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cd00fc833cdccf34f3cdf033000f1000c3000c3033300f1
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff330fcbc3f203fcfcff3
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 771055257
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cd00fc833cdccf34f3cd003c700f1000c0c0ccf0333000d
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff330fcbc3f203fcfcff3
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 774255277
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2c0fcb33cd3cf37f3cd003c700f1000c0c0ccf033033cd
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff3f0fcb000e03fcfcff3
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 777455277
noncomputable def c1509tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c4300d003c700f10c3c4c0ccf0330000c000c0c030300300031
noncomputable def c1509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cb00f2fcf340032c00c833cdccf3430cd0033700cdcc334f3cd
noncomputable def c1509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1509tll c1509tlr
noncomputable def c1509trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cfc0f3f0f3800f3c03cc03cec0f3bc3f2c0fc8c3f2c0038c3ce
noncomputable def c1509trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3c0fccc3f3f0fcccff3
noncomputable def c1509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1509trl c1509trr
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1509t⟩
theorem c1509tll_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tll.values = true := by
  decide +kernel
theorem c1509tlr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tlr.values = true := by
  decide +kernel
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1509tll c1509tlr (by decide +kernel) c1509tll_closed c1509tlr_closed
theorem c1509trl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509trl.values = true := by
  decide +kernel
theorem c1509trr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509trr.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1509trl c1509trr (by decide +kernel) c1509trl_closed c1509trr_closed
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 780655277
noncomputable def c1510tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dc03c430f1cc3c7c0cc000c0c0303033000f1
noncomputable def c1510tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcb03f230fc80032ccf34f3cdfcf3403f2
noncomputable def c1510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1510tll c1510tlr
noncomputable def c1510trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc3cef0f3803cec003800cec033b03ce
noncomputable def c1510trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1510trl c1510trr
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1510t⟩
theorem c1510tll_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tll.values = true := by
  decide +kernel
theorem c1510tlr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tlr.values = true := by
  decide +kernel
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1510tll c1510tlr (by decide +kernel) c1510tll_closed c1510tlr_closed
theorem c1510trl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510trl.values = true := by
  decide +kernel
theorem c1510trr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510trr.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1510trl c1510trr (by decide +kernel) c1510trl_closed c1510trr_closed
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 790255277
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcf0f0e00f3b000e0cf3403f2c303830f13333000f103cc00030300c0cc30303300cf1
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 796655277
noncomputable def c1512tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc0c3f0f0fc0ccf0303c3c0f0f33c0cf3030cc3c330330c00030300c3c030f30c3cf30
noncomputable def c1512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00d3ffc4300d3cfc4fcf10cfc43ff13c3c400f10c3c4c3cc30330cccc33f303cf1
noncomputable def c1512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c1512tll c1512tlr
noncomputable def c1512trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc303803f2c00380f32330c8c33233cc8c0320cf343fcd0fc34fc0d0cc34f30d3fc340c32
noncomputable def c1512trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3033cc3cf3003cf0fce0ff3830f30cf3803cec0f3b00ce03c3b0f0ec33380fce
noncomputable def c1512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c1512trl c1512trr
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c1512t⟩
theorem c1512tll_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tll.values = true := by
  decide +kernel
theorem c1512tlr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tlr.values = true := by
  decide +kernel
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c1512tll c1512tlr (by decide +kernel) c1512tll_closed c1512tlr_closed
theorem c1512trl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512trl.values = true := by
  decide +kernel
theorem c1512trr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512trr.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c1512trl c1512trr (by decide +kernel) c1512trl_closed c1512trr_closed
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 806255277
noncomputable def c1513tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cc003c4c0ccf033030cccc0c0000c000c0c0300c0c3000c
noncomputable def c1513tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf37c0cd0cf3733cd0033700cd0c3c730f10c034c0cd
noncomputable def c1513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1513tll c1513tlr
noncomputable def c1513trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff8c03e00ffb03fe30fcbc3f2000c803f2c0fcb003e
noncomputable def c1513trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff3003cf00f303fcfcff3
noncomputable def c1513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c1513trl c1513trr
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1513t⟩
theorem c1513tll_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tll.values = true := by
  decide +kernel
theorem c1513tlr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tlr.values = true := by
  decide +kernel
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1513tll c1513tlr (by decide +kernel) c1513tll_closed c1513tlr_closed
theorem c1513trl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513trl.values = true := by
  decide +kernel
theorem c1513trr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513trr.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c1513trl c1513trr (by decide +kernel) c1513trl_closed c1513trr_closed
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 809455277
noncomputable def c1514tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c400f1c03c430f130333c0cc000c0c030300303031
noncomputable def c1514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f23cf37f3cdc00c833cdcc03430cdcc33733cd
noncomputable def c1514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1514tll c1514tlr
noncomputable def c1514trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fe00ffb03fe30ff800fe30fcbc3f2c00fb00fe
noncomputable def c1514trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f03cc0ff3c3fcfcff3
noncomputable def c1514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1514trl c1514trr
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1514t⟩
theorem c1514tll_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tll.values = true := by
  decide +kernel
theorem c1514tlr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tlr.values = true := by
  decide +kernel
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1514tll c1514tlr (by decide +kernel) c1514tll_closed c1514tlr_closed
theorem c1514trl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514trl.values = true := by
  decide +kernel
theorem c1514trr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514trr.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1514trl c1514trr (by decide +kernel) c1514trl_closed c1514trr_closed
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 822255277
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc4c3cc33f3000f103fc0cff0000c0c0f030fc0c0cc
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf03fe03ffb0ffe03fcb003e0cf343fcd00fcb00fe
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 831855277
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cdfcf3730f1cc03433cdf033000f1000c0c0303033030f1
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff30ffcf3ff3f0ff8c0f3c00f803fe30ffbc0f3
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 2051055297
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2c0fcb33cd3cf37f3cd003c700f1000c0c0ccf033033cd
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003f3ff33ffcffff333fcfcff3f0fc80ff3c3fcc3ff3
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 22531055297
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf34c3f103fc4cff133f3000f1000c0c0cc30f30c0f1
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff00ffc0ffc0fff0ffc80ff300fc833f203fcb003f
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 771055337
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f343f203373cc03c4ccdcc3300c0c30f3000c0c3000330cc
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 774255357
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70cccf3030c00c000cc03330c
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20338fcd3cc40f133340f2
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 777455357
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cc330cccf303f000c033003c300c
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f343f2033830d03c43f10034ccd
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 780655357
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c4ff13cc73cc30c40f1cc333f0c03333000c3030c3c30cc
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0ce003830e0f3833203c8fcd3c34ccd00c83f2
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 790255357
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383f33f340f133343f230c70cccf3300c00c0330cc30f31
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 793455357
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc80ce3f340f133340f20cc73cc30c730c00c300cc330f31
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 796655357
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc40f1c3333cc30c73f0c03333000c3030c3c330c
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3f203383ce3334fcd3fc4c0d3c34332
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 799855357
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc70cc00c300ccc333cc
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce0ccc3f23fc4ccd3f340ce
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 806255357
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf30f0cc330c0c00c0330c03330c
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f203f8ccd3cc40f10034fcd
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 809455357
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc730cc3333ccc3c33f000c3030ccc300c
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f203f83fe3c34ccd33c4ff13034fcd
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 822255357
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc80fe33340f10fc4fcd30c70cccf3300c00c03f0cc30f31
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 825455357
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f33f343f133343f23cc73cc30c730c00c300cc3300f1
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 828655357
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccfcd03c4ccd0fcb3cc30c730c00c300cc330f31
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 831855357
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccfcd03c4ccd0fcb3cc30c730c00c300cc330f31
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 3331055377
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cc330cccf303f000c033003c300c
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc83f20fccfcd003430d3334c32
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 8451055377
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cf3cc8fcd30c83f203c70cccf3300c00c0330cc30ccd
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 9731055377
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0fc83f33cc8fcd30c80f203c73cc0cc730c00c300cc330ccd
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 21251055377
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fc83f330c8ccd3f34f3203c70cccf3300c00c03f0cc303f1
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 22531055377
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff3cc8fcd30c83f20fc73cc03c730c00c300cc330ccd
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 23811055377
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcf323f34c320fcb3cc03c730c00c300cc330ccd
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 25091055377
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcf323f34c320fcb3cc03c730c00c300cc330ccd
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 774255397
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc333ccccce3f343f23f3bff103c7cf1cf30030c0330ccf0c4ccd
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 777455397
noncomputable def c1541tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003700f13c3c7f0f1f03333031000c3000c3033000f1
noncomputable def c1541tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f200fcb03f230fc8f3cdf033433cdccf37f3cd
noncomputable def c1541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1541tll c1541tlr
noncomputable def c1541trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333300cfc0330ccccf3cef033833ceccf3bf3ce
noncomputable def c1541trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcccc0ff3c3fcfcff3
noncomputable def c1541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1541trl c1541trr
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1541t⟩
theorem c1541tll_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tll.values = true := by
  decide +kernel
theorem c1541tlr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tlr.values = true := by
  decide +kernel
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1541tll c1541tlr (by decide +kernel) c1541tll_closed c1541tlr_closed
theorem c1541trl_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541trl.values = true := by
  decide +kernel
theorem c1541trr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541trr.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1541trl c1541trr (by decide +kernel) c1541trl_closed c1541trr_closed
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 780655397
noncomputable def c1542tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03433cdcc3c4f0f1fc3c400f1c03c4c0cc000c0c030f033030f1
noncomputable def c1542tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcec033bc3f20003b000e00fcb03f23cf37f3cd000c8c3f2
noncomputable def c1542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1542tll c1542tlr
noncomputable def c1542trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccf33ce3cf3bf3ce30f3bc3cef033803cec0f3833ce
noncomputable def c1542trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3fcccc00f3c03cccff3
noncomputable def c1542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1542trl c1542trr
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1542t⟩
theorem c1542tll_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tll.values = true := by
  decide +kernel
theorem c1542tlr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tlr.values = true := by
  decide +kernel
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1542tll c1542tlr (by decide +kernel) c1542tll_closed c1542tlr_closed
theorem c1542trl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542trl.values = true := by
  decide +kernel
theorem c1542trr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542trr.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1542trl c1542trr (by decide +kernel) c1542trl_closed c1542trr_closed
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 790255397
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc40f130c7c313cc730cc33300c00c03300c333cc
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fccfce00ccc330fc80ceffc4ccd3f34cce
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 793455397
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c7cf1c0330cc00c00f00fc33cc
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f38c333ccc3f20c34ccd3f34cce
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 796655397
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff133c7cf1fcc73ccf0c40f1cc333f0c03333000c3030c3c30cc
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccc0f33f38cce0f38c330fc80320cc8ccd3034f0d3f3430e
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 809455397
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf337ff133c7cf1f0373ccf0c700c00c3030c3300f1
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccc3f330cfc333ccc3fe3ff8cfeff343f2f3fbffe
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 822255397
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c3103c4cf1c3303cc00c03f0c0333cc
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fccffe30cc3330fc8cfeffc4ccd3f343fe
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 825455397
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c43cccf300cc00c300cc333c31
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fccffe30cc3330fc8cfe33343cd3f343fe
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 828655397
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c73cc00c300cc333c31
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333ccc3fe3f343f233f8ffe
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 771055437
noncomputable def c1550tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f3003c300f0f030000c03030cc0c0003c
noncomputable def c1550tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334c0cdf033400cdf03f000f1c03c700cd
noncomputable def c1550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1550tll c1550tlr
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcfc3f2c0fc8c3f2fcf3433cdccf34f3cd00fc80ff3
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1550t⟩
theorem c1550tll_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tll.values = true := by
  decide +kernel
theorem c1550tlr_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tlr.values = true := by
  decide +kernel
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1550tll c1550tlr (by decide +kernel) c1550tll_closed c1550tlr_closed
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 774255457
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3733cd3cf37300dcc3c4300d0cf3700f1f03f000f1c03f00030300c000fc303f030f1
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3f0f3b03ce30f3bc3f2c0fc8c3f200f380ff3
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 777455457
noncomputable def c1552tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f10c0c400f1c03c4c0fc000c0c030000f3c0fc
noncomputable def c1552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3733cd3cf3700cd00037300d0033433cd
noncomputable def c1552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1552tll c1552tlr
noncomputable def c1552trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3803cec0f3800cec0fc8c3f2f0fcb00ce
noncomputable def c1552trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c1552trl c1552trr
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1552t⟩
theorem c1552tll_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tll.values = true := by
  decide +kernel
theorem c1552tlr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tlr.values = true := by
  decide +kernel
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1552tll c1552tlr (by decide +kernel) c1552tll_closed c1552tlr_closed
theorem c1552trl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552trl.values = true := by
  decide +kernel
theorem c1552trr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552trr.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c1552trl c1552trr (by decide +kernel) c1552trl_closed c1552trr_closed
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1553M : Machine 4 := unpackMachine4 780655457
noncomputable def c1553tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dc03c430f1cc3c7c0fc000c0c030303f000f1
noncomputable def c1553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fcbf3cd0cf3733cd3cf340032
noncomputable def c1553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1553tll c1553tlr
noncomputable def c1553trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc3cef0f3803ce0003800cec033b03ce
noncomputable def c1553trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1553trl c1553trr
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1553t⟩
theorem c1553tll_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tll.values = true := by
  decide +kernel
theorem c1553tlr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tlr.values = true := by
  decide +kernel
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1553tll c1553tlr (by decide +kernel) c1553tll_closed c1553tlr_closed
theorem c1553trl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trl.values = true := by
  decide +kernel
theorem c1553trr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trr.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1553trl c1553trr (by decide +kernel) c1553trl_closed c1553trr_closed
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 790255457
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x48065b1d0001b74ca05368800060d00015dba7c00048eae9d800139aba760000000328100383ab9732d160ebbcb8b4599aef2e009b000389400000000602d160000180026db74e25000e66ae5cc
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x329d20c0004ca7483026c01d5d1800e0ebb72e00399aedcb809b6f3574600000194e081c5ef35db94da35db9935368d779ab10001574f8953688003ab1071601d76e40003a65382
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1269193501) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x66bb1d775de779a8075dba75dbb3570eae74ca01940018000), (unpackWindows 5 3 5 0x1c026c9b440048000), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1269193501) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 793455457
noncomputable def c1555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f0c3fc30cf0cf3c303f0c3f033fc0c0f0000c0c030333c0c03c
noncomputable def c1555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c433f1003c430f1cc3c40f310fcc43331cc0c40331cccc73f31
noncomputable def c1555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c1555tll c1555tlr
noncomputable def c1555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf343fcd0f3373ccd0cf373f0d0c337300d0ffc73ff1ccc3730cd
noncomputable def c1555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fccc3ce03f38cfce03338ccce033c803f23033803ce
noncomputable def c1555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1555trl c1555trr
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1555t⟩
theorem c1555tll_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tll.values = true := by
  decide +kernel
theorem c1555tlr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tlr.values = true := by
  decide +kernel
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c1555tll c1555tlr (by decide +kernel) c1555tll_closed c1555tlr_closed
theorem c1555trl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trl.values = true := by
  decide +kernel
theorem c1555trr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trr.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1555trl c1555trr (by decide +kernel) c1555trl_closed c1555trr_closed
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 806255457
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c4f0f1fc3f000f10c3c430fccc3f3c030000c0c030303f0f0fc
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff80ff30cffb33fe3cff803f200ffbf00dcc034f00d0cf34c3fe
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 809455457
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c400f10c3c4c0fc000c0c030300f33031
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03fe30ff803f20c33730cd0cf34c0fe
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 822255457
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e2600018341c58ef1ae80000000ca05ce58ef1ae8e2f4000e7700048ef1ae0e3963bc6ba000e0ef15d4e39c3bc57501c70ef15d40270000e6500000000180c4d800006035360000180739c3bc5751cbd00039dc
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x329d20dcbd00778cee2f401de3380000065382e39601df5141c58077d45027001de3397a98003bb1003978d5cb53898003bb1e39d78d5cb40048065c1d000178d7895ce75e3572d071d78d5cb5ce58077d45
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626047776269) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771de201940018000), (unpackWindows 14 3 5 0xe717a72f404e17a9a713071dc739ce7038be396e72c0048000), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626047776269) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 825455457
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc43ff10cfc430f1cc3c733f1cc0c4c3fc33ff0c03c000c0c030303f000f1
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff80ff330ff8c0fe00ff80ffe00fc83fcdcff3433cdcc03730cdccf340ff2
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 831855457
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3730f1cc03433cdf03f000f1000c0c030303f030f1
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcfc3fe00fc803fe30ff80ff3
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 774255477
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcbf3cd00fcb33cdcc3c433cd3cf3700f1f03f000f1c03f00030300c000fc303f030f1
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3f0f3b03ce30f3b300ef0fc8300e00f380ff3
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 780655477
noncomputable def c1562tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c4300d0c3c730f13c3c7c0fc003c7c030000c0c030303f300f1
noncomputable def c1562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3b000ec0fc8c3f2f0fc80032300c8f3cd0cf3733cdfcf3403f2
noncomputable def c1562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1562tll c1562tlr
noncomputable def c1562trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3bf3cef0f3833ceccf3803cec0f38c0ce0033b00cef0338c3ce
noncomputable def c1562trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3c03cc30f3cc3cccff3
noncomputable def c1562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1562trl c1562trr
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1562t⟩
theorem c1562tll_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tll.values = true := by
  decide +kernel
theorem c1562tlr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tlr.values = true := by
  decide +kernel
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1562tll c1562tlr (by decide +kernel) c1562tll_closed c1562tlr_closed
theorem c1562trl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trl.values = true := by
  decide +kernel
theorem c1562trr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trr.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1562trl c1562trr (by decide +kernel) c1562trl_closed c1562trr_closed
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 822255477
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff300fcb303e003c40030303f033cd
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 9731055497
noncomputable def c1564tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13466633cd8dd1998cf2a1fba00197c47ee919e5f113460000ca80000000060009a0003794026919d9e537460000ca8
noncomputable def c1564tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26800298f409a46798b17ee919e62c409a00198b1000119d8a040048065a1d00133b16875fba00198b1
noncomputable def c1564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1564tll c1564tlr
noncomputable def c1564trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4cf319d200013b14e0800483319d2a3f60cc674a8fdcf31a4d7ee919a98f409a467663da3f60cc69340000065382
noncomputable def c1564trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d1f98cedbf7478000567dd1f98cd59c0006633b270000329d20c00058a74834d1e000143d347e633ddb
noncomputable def c1564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2816910498258) c1564trl c1564trr
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2180232816189) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x233c80198ced98ce79883319d8a01940018000), (unpackWindows 6 3 5 0x28fdbf7402689a3c0048000), c1564t⟩
theorem c1564tll_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tll.values = true := by
  decide +kernel
theorem c1564tlr_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tlr.values = true := by
  decide +kernel
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1564tll c1564tlr (by decide +kernel) c1564tll_closed c1564tlr_closed
theorem c1564trl_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564trl.values = true := by
  decide +kernel
theorem c1564trr_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564trr.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2816910498258) c1564trl c1564trr (by decide +kernel) c1564trl_closed c1564trr_closed
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2180232816189) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 21251055497
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3303f00fc80ff3003c40030303f033cd
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 771055537
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfcd0fc8ccd03c43f10f343fc03f30fc3fc003033c03f0c0f33fc
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 774255557
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc83ce33343f13fc4fcd03c43fccff00fc00c303cc3f0cf1
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 777455557
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf10ff33fc03c40fc00c003cc0f30fc
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20f383cd3fc40cd3334fcd
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 780655557
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc70fc00c3030c0f33fc
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce03cc00e3f340320fc80ce
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 790255557
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f33f34ff133343f203c70fccff303c00c0330ccf0cf1
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 793455557
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc83ce3f34ff133340f203c73fc0cc733c00c303cc3f0cf1
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 796655557
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f20f380f33334fcd3fc4c0d3c34332
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 799855557
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330fcc3f23334fcd0f380f133c70fc00c303ccff0ff1
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 806255557
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff33fc3ff30fc00c303c03f0cfc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20ff83cd0fc4ff13334fcd
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 809455557
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f33334fcd0fc80f133c70fc00c303ccff0ff1
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 822255557
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f33f34ff133343f233c73fc03c703c00c03f0c3f03f1
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 825455557
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fccfcd3fc4ccd0fc80f133c70fc00c303ccff03f1
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 828655557
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f33334fcd0fc80f133c70fc00c303ccff0ff1
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 831855557
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f33334fcd0fc80f133c70fc00c303ccff0ff1
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 2051055577
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf0fc8fcd33c8ff203c43fccff00fc00c303cc3f0ccd
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 3331055577
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0ff33fc03c40fc00c003cc0f30fc
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff20fcccf20f34fcd03c83f2
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 8451055577
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf0fc8fcd33c8ff203c70fccff303c00c0330ccf0ccd
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 9731055577
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc83f333c8fcd03c83f203c73fc0cc733c00c303cc3f0ccd
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 16131055577
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff33c83f23fc80f133370fc00c303ccff0fcd
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 21251055577
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff0fc8fcd33c8ff20fc73fc03c703c00c03f0c3f0ccd
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 22531055577
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc3f23f34cf23fc80f10fc70fc00c303ccff0ccd
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 23811055577
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff33c83f23fc80f133370fc00c303ccff0fcd
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 25091055577
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff33c83f23fc80f133370fc00c303ccff0fcd
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 774255597
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccd03c4cf1f3c70fc0ff303c00c303003f33fc
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f30f38fce3f37fcd0fcbfce
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 777455597
noncomputable def c1590tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c7f0f10c3c400f1c03c730f1303f3003cf00f3c030000c0c030000f3c0fc
noncomputable def c1590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd00fcb33cdfc33433cd3cf34c0cdf033400cdcc037f00dc0334f0cd
noncomputable def c1590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1590tll c1590tlr
noncomputable def c1590trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3003ccf3cefcf3b00f30cf38c3cef0f3803ce30fcbc3f2c0f3b33ce
noncomputable def c1590trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff3f303fcf33f3fc3cc33f33cfcf0ff3
noncomputable def c1590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1590trl c1590trr
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1590t⟩
theorem c1590tll_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tll.values = true := by
  decide +kernel
theorem c1590tlr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tlr.values = true := by
  decide +kernel
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1590tll c1590tlr (by decide +kernel) c1590tll_closed c1590tlr_closed
theorem c1590trl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trl.values = true := by
  decide +kernel
theorem c1590trr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trr.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1590trl c1590trr (by decide +kernel) c1590trl_closed c1590trr_closed
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 780655597
noncomputable def c1591tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f10c03730f1c03c430f13c3c4c0fcf03f3c030000c0c030f00f000f1
noncomputable def c1591tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xec0038c3f200fcb03f2f0fc8f3cdfcf3433cd3c337f0cdccf340032
noncomputable def c1591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1591tll c1591tlr
noncomputable def c1591trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03ccf3ce0cf3b33cefcf3b03ce30f3bc0cec0338c0ce00f3bc3ce
noncomputable def c1591trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff3f303fcf33f3fc3cc33f33cfcf0ff3
noncomputable def c1591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1591trl c1591trr
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1591t⟩
theorem c1591tll_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tll.values = true := by
  decide +kernel
theorem c1591tlr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tlr.values = true := by
  decide +kernel
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1591tll c1591tlr (by decide +kernel) c1591tll_closed c1591tlr_closed
theorem c1591trl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trl.values = true := by
  decide +kernel
theorem c1591trr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trr.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1591trl c1591trr (by decide +kernel) c1591trl_closed c1591trr_closed
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 793455597
noncomputable def c1592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c0fc33f0c0f00f000c3030ccc30f0
noncomputable def c1592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc4cf1cff033103c7cf1
noncomputable def c1592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1592tll c1592tlr
noncomputable def c1592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c1592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf30f38fceff3bcf3
noncomputable def c1592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1592trl c1592trr
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1592t⟩
theorem c1592tll_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tll.values = true := by
  decide +kernel
theorem c1592tlr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tlr.values = true := by
  decide +kernel
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1592tll c1592tlr (by decide +kernel) c1592tll_closed c1592tlr_closed
theorem c1592trl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592trl.values = true := by
  decide +kernel
theorem c1592trr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592trr.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1592trl c1592trr (by decide +kernel) c1592trl_closed c1592trr_closed
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 796655597
noncomputable def c1593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3334c0df3c4ff1ffc7c0d
noncomputable def c1593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1593tll c1593tlr
noncomputable def c1593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383f2ff340320cc800e
noncomputable def c1593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f30f38fceff38cf3
noncomputable def c1593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1593trl c1593trr
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593tll_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tll.values = true := by
  decide +kernel
theorem c1593tlr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tlr.values = true := by
  decide +kernel
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1593tll c1593tlr (by decide +kernel) c1593tll_closed c1593tlr_closed
theorem c1593trl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593trl.values = true := by
  decide +kernel
theorem c1593trr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593trr.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1593trl c1593trr (by decide +kernel) c1593trl_closed c1593trr_closed
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 809455597
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c7c0dc3f33fc00c3030c0f00f1
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff33ffbffeff343f20ff8cf3
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 825455597
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3337cf103c4cf10fc70fc0ff303c00c303003f33fc
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fcc3fe3ffbfcd0f34fcd0fcbffe
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 828655597
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c7c0dc3f33fc00c3030c0f00f1
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff33ffbffeff343f20ff8cf3
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 771063217
noncomputable def c1597tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0334c00df0034c0cd003c700f1000c00031c00c7000d
noncomputable def c1597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cbf3cd003cb00f20cf3733cdcc334f0cdfc334f3cd
noncomputable def c1597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1597tll c1597tlr
noncomputable def c1597trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccc3f3f0fcc33f3f0fc803f300fcb03f230fcb03f3
noncomputable def c1597trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcfcc0ff3c3fcfcff3
noncomputable def c1597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1597trl c1597trr
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1597t⟩
theorem c1597tll_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tll.values = true := by
  decide +kernel
theorem c1597tlr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlr.values = true := by
  decide +kernel
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1597tll c1597tlr (by decide +kernel) c1597tll_closed c1597tlr_closed
theorem c1597trl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trl.values = true := by
  decide +kernel
theorem c1597trr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trr.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1597trl c1597trr (by decide +kernel) c1597trl_closed c1597trr_closed
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 774271237
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f230fc8f3cdfcf3403f2c03c433cd000c3000c003c733cd
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33033bc0ce03fcfcff3
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 774271277
noncomputable def c1599tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf34f00dfc03700f1000c3000c003c4300d
noncomputable def c1599tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8c0323cf37f3cd000cbc032
noncomputable def c1599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1599tll c1599tlr
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff0f3cc3ccf0f3c03ccc0cef033800f30c3cc0ff3
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1599t⟩
theorem c1599tll_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tll.values = true := by
  decide +kernel
theorem c1599tlr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tlr.values = true := by
  decide +kernel
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1599tll c1599tlr (by decide +kernel) c1599tll_closed c1599tlr_closed
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 774271297
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fcbf3cdccf34f3cd00fc800f1c03c7000c000c0000c0c0c433cd
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcc003303fccc0ce0033b00cef033b0ff3
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 774271337
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccc3033030c003300330000c0c030330c3000c
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccccce00f3803f20c3c40cf10cf34c0ce
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 774271377
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cc0ff30c3cc03f230338f0f3300cbf00d0cf3400f1000c3000c3c037c032
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 774271397
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fc8c0ce300cc00f1000c3000ccc0c433cd
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 774271437
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f2c0fc8f3cd0cf3733cdfcf3700f100337003c000c03030003c700cd
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccc0cef0fc8000ef0338cff3
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 2) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 2) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 2) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 774271457
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fcbf3cdccf34f3cd00fc800f1c03c7003c000c0003c0c0c433cd
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccc0ce0033b00cef0338cff3
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 774271497
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcbc3f200fc8f3cdfcf3703f20cf3400f1c03c4c03c000c3003c3c0c733cd
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcf303303fcf30cef033830ce0c0cf0ff3
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 774271537
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff000f100ff303fc03ff0cff0c00f0c3f0000c0c0f003fc300fc
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfce03fccc0ce30f380fce0ff3403f203fc43ff10cf340ff2
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 774271597
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cbf00d0cf37300d000c3003c003c4f00d
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccf0f3fc3cc30f300fc8c0ce303cf30f3
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 777471217
noncomputable def c1609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf34f00dfc037000d000c000f1c03c4300d
noncomputable def c1609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8c0323cf37f3cd000cbc032
noncomputable def c1609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1609tll c1609tlr
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff0f3cc3ccf0f3c03ccc0cef033800f30c3cc0ff3
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1609t⟩
theorem c1609tll_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tll.values = true := by
  decide +kernel
theorem c1609tlr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tlr.values = true := by
  decide +kernel
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1609tll c1609tlr (by decide +kernel) c1609tll_closed c1609tlr_closed
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 2063871217
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcbf3cd00fcb03f20cf3733cd000c000f1c03c4f3cd
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003f3ff33ffcffff333fcfcff3f03380ff3c3fcc3ff3
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 8463871217
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20c3c40cf10cf340330000c0c030330c000f1
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f030f0033f000f3333803ce03fcf0c0f
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 14863871217
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f2c0fc8c3f2fcf3733cd3cf3403f2c033700f1003343031000c03030003c433cd
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003ffffcc003fcffcfcff30ffccfff3c3fcc003303fccc0ce0033b00cef0338cff3
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 21263871217
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3403f203fc43ff10cf34cff0003c4c3f0000c0c0f003fc033f1
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffc3fff00ff00fff03ff33f380ff330338c3ce03f3b003f
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 790271217
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3ce0c3800ec03b30e3f340cd3334f3000c0c3003c43f2
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 793471217
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3cecc383f2c0380ce3f340f1333433100c0c313cc40f2
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 8476671217
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cfc33b00ecc3b3ce3cc8fcd30c80f100c033033343f2
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 21276671217
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf383f3cc383f2c03b0ce30c8ccd3f340f100c03f00fc4f32
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 2079871217
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343f1ffc4ccdf0c40f100c00f00fc3cf1
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf330fcf3cec03b0ce3338fce
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 8479871217
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ffc4ccd3f340f100c3c31fcc7cf1
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf330fcf3cecc3b0ce3338fce
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 21279871217
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343f1ffc4ccdfcc40f100c00f0f0c7cf1
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc333ccc3f3333b3cec03b30ec338fce
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 806271297
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fc8c0fe300cc00f1000c3300ccc0c433cd
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 2) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 806271337
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe03fcc33cd00fc8003ecc03000f1000c030303003000cd
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 806271497
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03303fcff0fe303f8f0fe3c0cc00f10cf37f03c000c3303cfc0c403f2
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 2) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 806271537
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff0cffc0cff003fc30ff333fc0c3f3303c303f00ff0000c033f00ffc330fc
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff80ff330ff8c0fe00ff80ffe00fc80fcd0ff340ff1cfff000f10cf340ff2
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 14895871217
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0c33730cd3c334f031000c0f030fc0c000f1
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03fcc0cc0ff3cc0fc30fe300fbc03e303fb30fe
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 822271217
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fecff80fe0fcb03ec3f83cd0fc4ccd3fc003033c03f003c4fcd
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 825471217
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf0fe0fcb03e0ff8ff13334cf100c00f10fc4fcd
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 8508671217
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cfc3fb03eccfb3fe0fc8fcd33c80f100c03303334ff2
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 21308671217
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ffc3f8ff2c0fb3fe33c8ccd3f340f100c03f00fc43f2
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 2051079237
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd0fcbccdc3c4ccd3f343cccf300cc00c000cc3300f1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3cff3ffcc3f33fcbff2cfcf00f
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 2051079257
noncomputable def c1631tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f10033700f1000c400f1303c703cc30f33000c000c3003000f33c3cc
noncomputable def c1631tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f20cfcb03f2c03c803f230fc8f3cdfcf3433cd0c33730cdccf3400f2
noncomputable def c1631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1631tll c1631tlr
noncomputable def c1631trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff33ffcfcff3c3fcccff30ffccc3f3f0fcc03f33cfcbf3f2c0fcc0ff3
noncomputable def c1631trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcff3f3c3fcfcff3c0fcfc3f3cc0cf0003cc00ff033ccfcf
noncomputable def c1631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1631trl c1631trr
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1631t⟩
theorem c1631tll_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tll.values = true := by
  decide +kernel
theorem c1631tlr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tlr.values = true := by
  decide +kernel
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1631tll c1631tlr (by decide +kernel) c1631tll_closed c1631tlr_closed
theorem c1631trl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trl.values = true := by
  decide +kernel
theorem c1631trr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trr.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1631trl c1631trr (by decide +kernel) c1631trl_closed c1631trr_closed
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 2051079357
noncomputable def c1632tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030cc3c33000cc0fc30ff0c30330f30c03c30c30000c30030c0cc30cf0
noncomputable def c1632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3133cc40331300c4cc3130cc703cc03f330cccc03300ccc00f330fcc
noncomputable def c1632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1632tll c1632tlr
noncomputable def c1632trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f20cfc80cf20ff3430f20f3c830cd0f334c3f1303c4ccf133fc433cd
noncomputable def c1632trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf3333c03cf30f3cc30f33c3cc00f00fcc0ff33303cc0cf
noncomputable def c1632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1632trl c1632trr
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1632t⟩
theorem c1632tll_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tll.values = true := by
  decide +kernel
theorem c1632tlr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tlr.values = true := by
  decide +kernel
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1632tll c1632tlr (by decide +kernel) c1632tll_closed c1632tlr_closed
theorem c1632trl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632trl.values = true := by
  decide +kernel
theorem c1632trr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632trr.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1632trl c1632trr (by decide +kernel) c1632trl_closed c1632trr_closed
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 2051079437
noncomputable def c1633tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf0f00fcc3f003c00c0c30f0c0c3c
noncomputable def c1633tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ffc0ff33fc3ff00f1
noncomputable def c1633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1633tll c1633tlr
noncomputable def c1633trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33fcbff20fcc3f2f334fcdff373f2
noncomputable def c1633trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcc00fc03c3cf
noncomputable def c1633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1633trl c1633trr
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1633t⟩
theorem c1633tll_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tll.values = true := by
  decide +kernel
theorem c1633tlr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tlr.values = true := by
  decide +kernel
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1633tll c1633tlr (by decide +kernel) c1633tll_closed c1633tlr_closed
theorem c1633trl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633trl.values = true := by
  decide +kernel
theorem c1633trr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633trr.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1633trl c1633trr (by decide +kernel) c1633trl_closed c1633trr_closed
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 2051079477
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fc830323cf37f3cd00fcb00f10cf37003c000c0003c003c733cd
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cffffcc00cfc033c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 2051079557
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f103fc70ffc003c4c0f100ff303fc000c3003cc03f00ffc
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3c0ff33033cc3cf0cfc80ff20cf343fcd00fc83ff2
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 2051079577
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f23f34ccdf337fcd03c43fccff00fc00c003cc3f30f1
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cfc03f0cfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1637M : Machine 4 := unpackMachine4 3350279217
noncomputable def c1637tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x961000000a0d74e240000140400000000c50140a240000140696100058133840a7401604ce10389000005015d84001604ce29610005813282584001604ce17610005813280000000000c009610005813288984001604ca2261000581338
noncomputable def c1637tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1840a1604de75000a604e5615502a9813958550008a04e56156261000580a4da58400160293502a281395855029605813950408981604e5412a2605813950402581604e54140a740000385400090031581d2976058139504aa581604e541
noncomputable def c1637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411286068268565) c1637tll c1637tlr
noncomputable def c1637trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xa74e00000903610280000240d840e00000903000a604e5558800228139556240a8a04e5558902a9813955620002604e55588a74e0001602640a78015b9cc9840a0001602640a5c015b62740000003147026103800058099029781395562
noncomputable def c1637trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1840a4e5562a72a9605813425c00004e5562a72a2605813425d840a4e55698b022605813425c0a581604d097610280005760ca5d80001506f6102856e75ded029e00580c4f009600003405c00004e556227610293955897c00004e55698b
noncomputable def c1637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 206686467) c1637trl c1637trr
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184219737348993) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x8139401600056c58130031400050000c0000), (unpackWindows 22 3 6 0x40aa4002940a88002240a79029d2a9600a582a260089829760025840a5e961089841761025840a74e61039840a000240000), c1637t⟩
theorem c1637tll_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tll.values = true := by
  decide +kernel
theorem c1637tlr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlr.values = true := by
  decide +kernel
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411286068268565) c1637tll c1637tlr (by decide +kernel) c1637tll_closed c1637tlr_closed
theorem c1637trl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trl.values = true := by
  decide +kernel
theorem c1637trr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trr.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 206686467) c1637trl c1637trr (by decide +kernel) c1637trl_closed c1637trr_closed
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184219737348993) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 3382279217
noncomputable def c1638tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca05ca48000281b3120000a07f4700b98a80000000060134700b98a8d51c02e62a1cab00b98b0
noncomputable def c1638tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd51c02e55141fa1731eb9a7e85cc7ae41aa1731eb972ac00018540048065a1d02685cc7ae69aa1731eb9
noncomputable def c1638tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324728976653) c1638tlll c1638tllr
noncomputable def c1638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1398f674b547663d9aafd1d98f66a95660005ca600000194e0a8e50005ca64d1d98f66abf4fe63da4d4d3f98f693754fe63da4dfd3598f693400d663da4d4d3598f693754d663da4d003f98f69368e51731ed9
noncomputable def c1638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4348386710853) c1638tll c1638tlr
noncomputable def c1638trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa394000120f54fe63d9d2fd3f98f674800fe63d9d24d3598f674b54d663d9d2fd3598f674934fe63d9d2
noncomputable def c1638trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7e91ecfeee9aa47b3fbb07e91ecfeec09a47b3fbb0000329d20c09a000371700011ecf49c1aa47b3fbb
noncomputable def c1638trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470489429123) c1638trll c1638trlr
noncomputable def c1638trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa7e91ecf5fe9aa47b3d7f07e91ecf5fc09a47b3d7fa7e85cc5ddc00047b3d7f06a91ecf5fe9aa1731777a7e91ecffac1aa1731777a6a91ecffac00047b3feb02691ecffac1aa47b3feb07e91ecffac1fa1731777
noncomputable def c1638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810250812263) c1638trl c1638trr
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3596868050) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x198f405c973100ca00140018000), (unpackWindows 21 3 5 0x7e9fd53e9a7c00ffe9ad5349a6800d3956a7e80fd29aa03540269fa3b547268e559947280048000), c1638t⟩
theorem c1638tlll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tlll.values = true := by
  decide +kernel
theorem c1638tllr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tllr.values = true := by
  decide +kernel
theorem c1638tll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324728976653) c1638tlll c1638tllr (by decide +kernel) c1638tlll_closed c1638tllr_closed
theorem c1638tlr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tlr.values = true := by
  decide +kernel
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4348386710853) c1638tll c1638tlr (by decide +kernel) c1638tll_closed c1638tlr_closed
theorem c1638trll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trll.values = true := by
  decide +kernel
theorem c1638trlr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trlr.values = true := by
  decide +kernel
theorem c1638trl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470489429123) c1638trll c1638trlr (by decide +kernel) c1638trll_closed c1638trlr_closed
theorem c1638trr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trr.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810250812263) c1638trl c1638trr (by decide +kernel) c1638trl_closed c1638trr_closed
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3596868050) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 4614279217
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcbf3cd00fcb03f20cf3733cd000c000f1c03c4f3cd
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cfff3fffccc0cff3fcc3ff303fcf0ff333fcf3ff3
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 4630279217
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333c0ff33033f0f0ec003b0c0e00f3833cd0c3c40cf103cc00030300c0cc30003c403f2
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 4662279217
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd0ff3433f103fc43ff103fc0cff0000c0c0f030fc000f1
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c0ff33033cc3cfc0ff80ffe03fcb003ec03fb0ffe
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 5910279217
noncomputable def c1642tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xe29900000c1568a6400003054e2890000050164c240000140400000000c50179638015c84a0e299005711300000000000c00950e005721289d438015c84a1a29900571130
noncomputable def c1642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x58e280005709800277218d4950000000c51c09438a00015c2650e2857116995638a15c45a650095057218ce409d415c8633901e5857218ce4a68a15c45a65
noncomputable def c1642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 38657938461) c1642tll c1642tlr
noncomputable def c1642trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x38a68015c291c950e00000a0f009500003385c00008634de2750e280000240ca64c0000090300025c8634d4800277218d35200079c863956800000c51c903
noncomputable def c1642trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x218d37a7de58e00570a870275057213a3c079615c84e8f29a28000565cc00008639677b00079c863593d438a0001597358e28000565ce750e00570a87
noncomputable def c1642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 460257291078215) c1642trl c1642trr
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182845347814438) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1c86315c84015c0031400050000c0000), (unpackWindows 18 3 6 0x9c001e68a68e29a68a64e29901e5809d400951e58e9d438950e29930a68a58e29438a000240000), c1642t⟩
theorem c1642tll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tll.values = true := by
  decide +kernel
theorem c1642tlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlr.values = true := by
  decide +kernel
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 38657938461) c1642tll c1642tlr (by decide +kernel) c1642tll_closed c1642tlr_closed
theorem c1642trl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trl.values = true := by
  decide +kernel
theorem c1642trr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trr.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 460257291078215) c1642trl c1642trr (by decide +kernel) c1642trl_closed c1642trr_closed
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182845347814438) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 5942279217
noncomputable def c1643tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x94055db74c5430900000501000000003140400090031501d6123001576ca0c2940055db300000000000c00940c0055db288503001576ca0c28900000501
noncomputable def c1643tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x94215db7507d40c2855db7545230a1576dd510008576dd41f506121576dd314214055db74c528501576dd310184855db74c526121576dd31
noncomputable def c1643tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 9140050517297) c1643tlll c1643tllr
noncomputable def c1643tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8576dd3d0a140c5db75f2a6123176dd7ca800095db74f4248c2800055c98a50c000157266128576dd41f400000031470240c2800055c98940c5db75f2a
noncomputable def c1643tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc51c9036126176dd7d29030a00000903294300000240c94185db75f4a8508576dd3d0984a15db74f420006176dd7d2a14185db75f4a
noncomputable def c1643tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 162871027126082) c1643tlrl c1643tlrr
noncomputable def c1643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 585083492192381) c1643tll c1643tlr
noncomputable def c1643trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x49849b75f84cd28506dd7e13301849b75f84cd06126dd7e13300941b75f84cc08506dd7e13330a500000305c02500000cc1700001b74f609d08506dd7e133
noncomputable def c1643trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x108506dd7e16300001b75f858c02506dd7e16302141b75f858d030a0001545f2506176dd48fe14185db7523f6126176dd48fd230a0001545f
noncomputable def c1643trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 104651510335) c1643trll c1643trlr
noncomputable def c1643trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x6121576cc770214055db31dd08501576cc774a14055db31de140c0055ca6f01849b75f858d06126dd7e16349849b75f858d848c0055ca6f
noncomputable def c1643trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x126126dd3d8874a141b74f621c06126dd3d88741849b74f621c08506dd3d8874984855db31dc00006dd3d88700941b74f621d08506dd3d887
noncomputable def c1643trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 288149715995767) c1643trrl c1643trrr
noncomputable def c1643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 325800882069859) c1643trl c1643trr
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 162779260520975) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x176dd1576c01570031400050000c0000), (unpackWindows 24 3 6 0x61286142125084002161262141825060001830a5126124184806124a141085002140025029431848c85030940c48c29030a000240000), c1643t⟩
theorem c1643tlll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlll.values = true := by
  decide +kernel
theorem c1643tllr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tllr.values = true := by
  decide +kernel
theorem c1643tll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 9140050517297) c1643tlll c1643tllr (by decide +kernel) c1643tlll_closed c1643tllr_closed
theorem c1643tlrl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlrl.values = true := by
  decide +kernel
theorem c1643tlrr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlrr.values = true := by
  decide +kernel
theorem c1643tlr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 162871027126082) c1643tlrl c1643tlrr (by decide +kernel) c1643tlrl_closed c1643tlrr_closed
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 585083492192381) c1643tll c1643tlr (by decide +kernel) c1643tll_closed c1643tlr_closed
theorem c1643trll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trll.values = true := by
  decide +kernel
theorem c1643trlr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trlr.values = true := by
  decide +kernel
theorem c1643trl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 104651510335) c1643trll c1643trlr (by decide +kernel) c1643trll_closed c1643trlr_closed
theorem c1643trrl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trrl.values = true := by
  decide +kernel
theorem c1643trrr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trrr.values = true := by
  decide +kernel
theorem c1643trr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 288149715995767) c1643trrl c1643trrr (by decide +kernel) c1643trrl_closed c1643trrr_closed
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 325800882069859) c1643trl c1643trr (by decide +kernel) c1643trl_closed c1643trr_closed
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 162779260520975) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 8451079217
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03c3f3003c30f3f340cd3334f3000c0c3003c43f2
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 9750279217
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0ce0fcf30f3f340f13334c3100c03303cc43f2
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 9782279217
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc3f203fb00f33340f10fc4c3100c03f03cc4fcd
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 11030279217
noncomputable def c1647tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3140615a100000a0d85685965c456168556597115825685965c456212890000050185684565c456168551597115825684565c456215a1005711280000000000c0095a10057112800954565c4560025565971158
noncomputable def c1647tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8568400ce593495a13137964d85685970c5935685565c3164d25685970c593495a10033964d85684570c5935685515c3164d25684570c593400097937961d00024c4de587400093937961d00954570c5934025565c3164d
noncomputable def c1647tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 38657938973) c1647tlll c1647tllr
noncomputable def c1647tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x85684565965c555a16596597185684015965c615a10001597155684015965c555a1159659718568597116954000965c45a55256859711695495a17937964d25684e4de593615a13937964d85685e4de593555a100015971
noncomputable def c1647tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x95a13137935a85684c4de4d6800090033935a00001e4de1c09684a00015c2600024c4de4d6800000031470200000c4de1c08025665c45a850095857116a15685615c45a855a15997116a14000039378702
noncomputable def c1647tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 586732891691377) c1647tlrl c1647tlrr
noncomputable def c1647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 586732013065805) c1647tll c1647tlr
noncomputable def c1647trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x255585659721a155615965c86855580159721a15a165c3136a2555801597219685600565c865a159970c4da8000965c3136a00959970c4da8025615c3136a25685e4de4d6a15a17937935a5a158570c4da895a165c3136a
noncomputable def c1647trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5a158015c84cc95561597213325558015c84cc00000ce4de27000013793789e155600572133009580003385c00000c51c903000013787240d685665965c86255599659721a155665965c865a1280000240c000070c4de27
noncomputable def c1647trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 396193915362438) c1647trll c1647trlr
noncomputable def c1647trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x25669965c311e159a65970c475a168565c311c959a15970c4785668565c311c025a65970c4785668015c311d68560000e13b25668015c311e1556659721335a158565c84cc9556659721335a159965c84cc025a15970c47
noncomputable def c1647trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2564de4de875a15937937a1c025670c4de8700959379385ed68564de4e17b5a159c3137a1d685670c4e17b00958339385ee15a170c4d55b00025c313556c95a170c4d55b00959c31385ed68560ce4e17b
noncomputable def c1647trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 396212437453895) c1647trrl c1647trrr
noncomputable def c1647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 586409427018035) c1647trl c1647trr
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 40688391002) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0x1e4de39378c4de65970565c0057196591596401594de4c339370c4c00ce65c30570c0031400050000c0000), (unpackWindows 11 3 6 0x215a125685685685558955600959685500955684a000240000), c1647t⟩
theorem c1647tlll_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlll.values = true := by
  decide +kernel
theorem c1647tllr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tllr.values = true := by
  decide +kernel
theorem c1647tll_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 38657938973) c1647tlll c1647tllr (by decide +kernel) c1647tlll_closed c1647tllr_closed
theorem c1647tlrl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlrl.values = true := by
  decide +kernel
theorem c1647tlrr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlrr.values = true := by
  decide +kernel
theorem c1647tlr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 586732891691377) c1647tlrl c1647tlrr (by decide +kernel) c1647tlrl_closed c1647tlrr_closed
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 586732013065805) c1647tll c1647tlr (by decide +kernel) c1647tll_closed c1647tlr_closed
theorem c1647trll_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trll.values = true := by
  decide +kernel
theorem c1647trlr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trlr.values = true := by
  decide +kernel
theorem c1647trl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 396193915362438) c1647trll c1647trlr (by decide +kernel) c1647trll_closed c1647trlr_closed
theorem c1647trrl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trrl.values = true := by
  decide +kernel
theorem c1647trrr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trrr.values = true := by
  decide +kernel
theorem c1647trr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 396212437453895) c1647trrl c1647trrr (by decide +kernel) c1647trrl_closed c1647trrr_closed
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 586409427018035) c1647trl c1647trr (by decide +kernel) c1647trl_closed c1647trr_closed
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 40688391002) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 11062279217
noncomputable def c1648tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x46b0c800000503400012001851c1da3d8c8000002804c8a12000000a01a300c800000280400000000030a01e71b4f1bd877d804ae77c6f61df087f1b4f1bd877d8000013c6f3336380000000000018011ac32002932e28af9a8800aa75c02be6a2002a9d7d8
noncomputable def c1648tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x2be6a20000ced350025fdec3d234f47237a149a494dd12b9dc4e37a13344ae77738de84cd002575ec3bed3b400013799aa5c7dabb29800015c29472358149974c65000005e666c8095eca6a00005404d1239180063161d6be6a20000c80c5
noncomputable def c1648tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 1250080070685) c1648tlll c1648tllr
noncomputable def c1648tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x1dc2ae318c4cdc5d362b8c63133715ff38d7b0efc5a5e71b4dce37ac6144bf8d7b0efc5a5e7ce35ec3bf1695fc6d3138deb185e71b4c4e37ac616157cc154eb91457fcf9dec3d234f79f3e77b0f48d3db15f30553ae4515fc6d3738deb185
noncomputable def c1648tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x91d138de668e1c8d6052691ba6b351ec000055266000005e66a8f90b351800000552667b29a8000318a080000030e940e0258645000014989ac57aa154e4d9e5d362b8c9b733716157aa154e4d9e5000000006143808000120018c3a3a
noncomputable def c1648tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 134029244012219845) c1648tlrl c1648tlrr
noncomputable def c1648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 21390413276679485) c1648tll c1648tlr
noncomputable def c1648trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x30a1c480c0000074a071203b15ea8c9b738ecb9f38d7b0f49f8a855ea8c9b738ec96191400000120312fe35ec3d27e2a369b1738dec35e002575ec3d27da87237a318c4e32a855f3055393cc8ac57cc154e4f3225cee15ce37b0d79ff38d7b0f49f8a
noncomputable def c1648trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x95dc6f3376ab123919348ddeacc00021c6f33546f00247031875194d1ac4c00293485f46f65000a4daa4f35180000003233cd47b000000c8cc0091c00003181794d50000000605f6537000000181700000031874a09c72358000033233
noncomputable def c1648trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 55115190787) c1648trll c1648trlr
noncomputable def c1648trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x2157cc0064da373b15f30019368dcddc2af36e71bd57e7cf9e1e93f9c6ebd5d80064db94fd362bcdb9c6f55c0097f87a4fe71b12ff9e1e93f9c6e157cc00631a31346f650018c6235c48e46c6271bcf7b15f30018c68c4dff3e787a4fe71b
noncomputable def c1648trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x1ff38dc6f61d3d3e7ce371bd874f4f9c6c5c6f61e9bf12bad71bd87a6fdfc6c5c6f61e9bf12fe371bd874f4ddc2aea7279ab9bd362ba9c9e6ae6e369b136e71af7b8da6c3189c6bded73b8536e71af7baf576000aa69e4ebe690002a9c9af
noncomputable def c1648trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 104629854568296315) c1648trrl c1648trrr
noncomputable def c1648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 1342081826491) c1648trl c1648trr
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 193314347690007266) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 7 0xbd87a4db9c58c4e2154e4e37b0dce37a271bc326dc003268c63138de6600631bccd5000aa4293480c61d1874a000a4c003180000c000c28000140000600000), (unpackWindows 34 3 7 0x3351edcf9f37fcf9897fcebd5d9ce3697f1b4d8af9a157cd1b4d8d362bbb855ec57ab0abd5abb29d7cd451bd95cf9c67fce3097f1973b859a8c00025f8e46f44ae76f6535002570e46b048e468d619002472c32280001200000), c1648t⟩
theorem c1648tlll_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tlll.values = true := by
  decide +kernel
theorem c1648tllr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tllr.values = true := by
  decide +kernel
theorem c1648tll_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 1250080070685) c1648tlll c1648tllr (by decide +kernel) c1648tlll_closed c1648tllr_closed
theorem c1648tlrl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tlrl.values = true := by
  decide +kernel
theorem c1648tlrr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tlrr.values = true := by
  decide +kernel
theorem c1648tlr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 134029244012219845) c1648tlrl c1648tlrr (by decide +kernel) c1648tlrl_closed c1648tlrr_closed
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 21390413276679485) c1648tll c1648tlr (by decide +kernel) c1648tll_closed c1648tlr_closed
theorem c1648trll_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trll.values = true := by
  decide +kernel
theorem c1648trlr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trlr.values = true := by
  decide +kernel
theorem c1648trl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 55115190787) c1648trll c1648trlr (by decide +kernel) c1648trll_closed c1648trlr_closed
theorem c1648trrl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trrl.values = true := by
  decide +kernel
theorem c1648trrr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trrr.values = true := by
  decide +kernel
theorem c1648trr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 104629854568296315) c1648trrl c1648trrr (by decide +kernel) c1648trrl_closed c1648trrr_closed
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 1342081826491) c1648trl c1648trr (by decide +kernel) c1648trl_closed c1648trr_closed
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 193314347690007266) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 14851079337
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fc33cd00fc80ff3cc03000f1000c030303003000cd
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 14851079397
noncomputable def c1650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3333cccf3c0ff000c0c3033c3ff0
noncomputable def c1650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03c70f10334ccd
noncomputable def c1650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1650tll c1650tlr
noncomputable def c1650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff3ffcc03fffc83f30fcb3f23fcb3f3
noncomputable def c1650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc0ffccfcf3ffcff0ff
noncomputable def c1650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c1650trl c1650trr
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1650t⟩
theorem c1650tll_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tll.values = true := by
  decide +kernel
theorem c1650tlr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tlr.values = true := by
  decide +kernel
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1650tll c1650tlr (by decide +kernel) c1650tll_closed c1650tlr_closed
theorem c1650trl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650trl.values = true := by
  decide +kernel
theorem c1650trr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650trr.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c1650trl c1650trr (by decide +kernel) c1650trl_closed c1650trr_closed
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 14851079437
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf3340cd03c70f1c334ffc33f3cfc30f003030c3c30f0f3ffc
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3fc03fc0fc3ff3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1652M : Machine 4 := unpackMachine4 14851079477
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ffcc3fcf0ff303fc03f203fcc30ff3c0c800f10cf34f03c000c3303cfc0f3f032
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 14851079537
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff0cffc0cff003fc30ff333fc0c3f3303c303f00ff0000c033f00ffc330fc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffc0ff3303fcc3ff00fc80fcd0ff340ff1cfff000f10cf340ff2
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 14851079557
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ccd03370cdf3340f13ff3ffc33f003030c0c3cf3f30f1
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0ffc0fc0ff0fffff3cfccff3ffc83f2cfc8ff20fcc03f
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 14851079597
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdc3370f10334ccdfff3cfc3ff0c3c00c0c3033f00f1
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ff03f03fc3ffffcf3f33fcfff2cfc8ff20fcc03f
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 16150279217
noncomputable def c1656tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x44a6c01624ce113914d58933844e4401624ce11391005793386ce44015e4ce1b391005893386ce45355e4ca095910057932844e45355e4ca11391005793280000000000c0000004d5783006ce44015e4ca095914d579328
noncomputable def c1656tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3913856624e00a6ce159893803912996624dc0e44a559893705912956624dc1644a659893705912856624dc000094d5893583912856624dc1b3916598933844a6d35624ce113916598933844a6d96624ce0000055989370
noncomputable def c1656tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 478911625990968) c1656tllll c1656tlllr
noncomputable def c1656tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x256440000283495914d578a0d0000157831405b39100000501000000003140400006624c50144e2400001404a6ce6598938044a24000014040256559893803913956624e00a6ce559893803913996624e01139100000501
noncomputable def c1656tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x29b3857938114025615e4e04544a6d989354e513916624d5396ce45989354e4e44e15e4e0456ce45989354a400005624dc2544e45989354a400097831561d6ce440000385400090031561d0002624c5587495916624d529
noncomputable def c1656tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 302988467899925) c1656tllrl c1656tllrr
noncomputable def c1656tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2568752763776) c1656tlll c1656tllr
noncomputable def c1656tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6ce4556622934959155988a4d2564456622935139115988a4d6ce4456622935139155988a4d3913998938114e44e5624e04529b3958938114e44e1624e04529b3957938114025655e4e04529b3858938114a6ce6624e045
noncomputable def c1656tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x44e4401593995b39100564e656ce4624d53995129b00014e6544e4624d53995129b89354e6544e4400053995129b6624ce55000259893556513916624ce556ce4596622934959165988a4d6ce4598933955b39100014e65
noncomputable def c1656tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 302990172392013) c1656tlrll c1656tlrlr
noncomputable def c1656tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x39128589371b5644a1624dc6d6ce4596593995129b55964e6544e4596593995129b65964e6544e4556593995b39115964e6544a6c56593995129b4d564e6544e4535593995b3914d564e6544e4456593995b39155964e65
noncomputable def c1656tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x44e3401596625b38d0056598929c3624d56624e80d0001598901c3624d56624e80d893559895a03624d565e5680d000159793a03624d565e5644a6624dc6d59129589371b4e44a6624dc6d3a034000565e4a70d00015989
noncomputable def c1656tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251007923969133) c1656tlrrl c1656tlrrr
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301931911597669) c1656tlrl c1656tlrr
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251025099644997) c1656tll c1656tlr
noncomputable def c1656trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3a03556596625138d659659896ce3556596624e80d1596598944e3556596624a70d559659896ce3456596624e80d4d56598944e3456596625b38d4d5659893a03401596625138d4d56598929c3535596624a70d15965989
noncomputable def c1656trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x25680015988d8001c4d56623644e80015988d8000089355e2644a70015988d9b3a0005662365912800057898000089314702391280005789800000031470229c3596596624e80d6596598900001e0c51c08e44e00015e26
noncomputable def c1656trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 478894852823433) c1656trlll c1656trllr
noncomputable def c1656trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6ce81565988d8e44e6596623644a71565988d8e44e5596623629b39565988d913a05596623644e80565988d8a6ce1596623644a70565988d895a04d56623644e81355988d9b3a04d56623639138565988d9b3a015966236
noncomputable def c1656trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3147240c00004c51c903591280000240ce44a89355e6e5912a24d579b8e44e0000090329b3a24d58918a6ce000162463913a24d58919b3a06596623644a71965988d913a0659662363913800058918025689356246
noncomputable def c1656trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183405397828150) c1656trlrl c1656trlrr
noncomputable def c1656trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301937498415670) c1656trll c1656trlr
noncomputable def c1656trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6ce800162353c001c4d588d4f44a700162353db3a04d578d4f25681355e353d13a000588d4f25680015e353d13a000578d4f6ce80015e353c025655e0d11729b380000445c02560000d117009599893445d13a04d578d4f
noncomputable def c1656trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x391399662353ca6ce65988d4f44e815662353ca6ce55988d4f44a715662353db3a055988d4f6ce805662353d129c15988d4f44e805662353ce44e15988d4f44e813562353db3a04d588d4f29b385662353ce44e55988d4f
noncomputable def c1656trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301937498557775) c1656trrll c1656trrlr
noncomputable def c1656trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x391385659459ca6ce15965167391393559459ce44e0056516729b380159459ca6ce4d5651673913a24d5459ce44e0001516729b380005459ce44e6624d15744e819662353db3a065988d4f29b399893455ca6ce89355167
noncomputable def c1656trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3912996596e2d644a65965b8b3912956596e2ce44a15965b8b5912856596e2d644a55965b8b3912935596e2ce44a00565b8b5912801596e2ca6ce6596516729b395659459ce44e659651675912a24d56ded644a4d565b8b
noncomputable def c1656trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251025094496615) c1656trrrl c1656trrrr
noncomputable def c1656trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301937905405263) c1656trrl c1656trrr
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251023658586391) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183674282072457) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x196625598856624d58801624d578015e6596556591596535590056624d56624e24c57831400c50001557830000c0000), (unpackWindows 16 3 6 0x25681b3a044e81129c00071129b0095895916ce45139129b38e44e59128e44a000240000), c1656t⟩
theorem c1656tllll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tllll.values = true := by
  decide +kernel
theorem c1656tlllr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlllr.values = true := by
  decide +kernel
theorem c1656tlll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 478911625990968) c1656tllll c1656tlllr (by decide +kernel) c1656tllll_closed c1656tlllr_closed
theorem c1656tllrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tllrl.values = true := by
  decide +kernel
theorem c1656tllrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tllrr.values = true := by
  decide +kernel
theorem c1656tllr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 302988467899925) c1656tllrl c1656tllrr (by decide +kernel) c1656tllrl_closed c1656tllrr_closed
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2568752763776) c1656tlll c1656tllr (by decide +kernel) c1656tlll_closed c1656tllr_closed
theorem c1656tlrll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrll.values = true := by
  decide +kernel
theorem c1656tlrlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrlr.values = true := by
  decide +kernel
theorem c1656tlrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 302990172392013) c1656tlrll c1656tlrlr (by decide +kernel) c1656tlrll_closed c1656tlrlr_closed
theorem c1656tlrrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrrl.values = true := by
  decide +kernel
theorem c1656tlrrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrrr.values = true := by
  decide +kernel
theorem c1656tlrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251007923969133) c1656tlrrl c1656tlrrr (by decide +kernel) c1656tlrrl_closed c1656tlrrr_closed
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301931911597669) c1656tlrl c1656tlrr (by decide +kernel) c1656tlrl_closed c1656tlrr_closed
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251025099644997) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trlll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trlll.values = true := by
  decide +kernel
theorem c1656trllr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trllr.values = true := by
  decide +kernel
theorem c1656trll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 478894852823433) c1656trlll c1656trllr (by decide +kernel) c1656trlll_closed c1656trllr_closed
theorem c1656trlrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trlrl.values = true := by
  decide +kernel
theorem c1656trlrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trlrr.values = true := by
  decide +kernel
theorem c1656trlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183405397828150) c1656trlrl c1656trlrr (by decide +kernel) c1656trlrl_closed c1656trlrr_closed
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301937498415670) c1656trll c1656trlr (by decide +kernel) c1656trll_closed c1656trlr_closed
theorem c1656trrll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrll.values = true := by
  decide +kernel
theorem c1656trrlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrlr.values = true := by
  decide +kernel
theorem c1656trrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301937498557775) c1656trrll c1656trrlr (by decide +kernel) c1656trrll_closed c1656trrlr_closed
theorem c1656trrrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrrl.values = true := by
  decide +kernel
theorem c1656trrrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrrr.values = true := by
  decide +kernel
theorem c1656trrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251025094496615) c1656trrrl c1656trrrr (by decide +kernel) c1656trrrl_closed c1656trrrr_closed
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301937905405263) c1656trrl c1656trrr (by decide +kernel) c1656trrl_closed c1656trrr_closed
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251023658586391) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183674282072457) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 16182279217
noncomputable def c1657tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33400f1c03c7300d3cfc3f3f0000c033f0ccfc33031
noncomputable def c1657tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff37cfcd0ff373fcd03f370fcdccf34f3cdfcf34cfcd
noncomputable def c1657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1657tll c1657tlr
noncomputable def c1657trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff3f3fccc03303fcf0ff3f0fc8c0fe00fcb03f230fcbc0fe
noncomputable def c1657trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ffc03ffc0ffcc3ff300fcc0ffcffccfff3fffcfc0ff
noncomputable def c1657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c1657trl c1657trr
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262093) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1657t⟩
theorem c1657tll_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tll.values = true := by
  decide +kernel
theorem c1657tlr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tlr.values = true := by
  decide +kernel
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1657tll c1657tlr (by decide +kernel) c1657tll_closed c1657tlr_closed
theorem c1657trl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657trl.values = true := by
  decide +kernel
theorem c1657trr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657trr.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c1657trl c1657trr (by decide +kernel) c1657trl_closed c1657trr_closed
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262093) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 17446279217
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fcc0ff00fcb303e03fcf30cd0cf3400f1000c0f0300c3373032
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 21251079217
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f0fc83f303fc3cd0fc4ccd3fc003033c03f003c4fcd
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 22550279217
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3ce0fcf33f3f34ff133340f100c033033c43f2
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 22582279217
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc3f20ffb03f33343f13fc40f100c03f033c4fcd
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 23811079217
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff0fcf03fc3fccf20fc8ccd00c00f13f34ff2
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 25110279217
noncomputable def c1663tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330dccc3400f1cc037f00d3ccc3f330000c03330cccc33031
noncomputable def c1663tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd00fcb3ccd3f337fccd33337cccdfcc34f0cd033343ccd
noncomputable def c1663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c1663tll c1663tlr
noncomputable def c1663trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf30f3cff0f3033ccccf3303cfc0f3f0338c033f00ccf0f3
noncomputable def c1663trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33f303fc033fc0cfcc33fccfcc0ff33f3cffcf30cfcfc03f
noncomputable def c1663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1663trl c1663trr
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1663t⟩
theorem c1663tll_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tll.values = true := by
  decide +kernel
theorem c1663tlr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tlr.values = true := by
  decide +kernel
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c1663tll c1663tlr (by decide +kernel) c1663tll_closed c1663tlr_closed
theorem c1663trl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663trl.values = true := by
  decide +kernel
theorem c1663trr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663trr.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1663trl c1663trr (by decide +kernel) c1663trl_closed c1663trr_closed
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 25142279217
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f23ff37ffcdfcf3433cd3cf343fcd3c33400f1fc037f3f0000c0f3f0cc0c7f0cd
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3fff03fcc3fff00fcfff3fffccc0ff03fccf3f3fcfcff0f3f00ccf0f30cfcc3ff3
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 774295297
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0ce3f343f200cc0f1303430c00c000c30c4ccd
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 806295297
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0343031cc0c400f1cc030030c000c0000c0c0300f0c
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3300cc00f300fccc0fe0cf3403f2003f80033
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 774295497
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7f00d03cf0f031fc0c7f03c0ccf3c03c000c0c03c3c0f3333c
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303fcf3033fc0ccf0f3cc338f0ce0cf3403f20c33bf0ce
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 777495497
noncomputable def c1668tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc0c3cf0f033000c0c30f0c0f30
noncomputable def c1668tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330dffc700df0340f1fcf3c31fcc7cf1
noncomputable def c1668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1668tll c1668tlr
noncomputable def c1668trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3f37fcd0fcbccd03370cd33373cd
noncomputable def c1668trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcff333f3bfcef0cccf3
noncomputable def c1668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1668trl c1668trr
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1668t⟩
theorem c1668tll_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tll.values = true := by
  decide +kernel
theorem c1668tlr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tlr.values = true := by
  decide +kernel
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1668tll c1668tlr (by decide +kernel) c1668tll_closed c1668tlr_closed
theorem c1668trl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668trl.values = true := by
  decide +kernel
theorem c1668trr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668trr.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1668trl c1668trr (by decide +kernel) c1668trl_closed c1668trr_closed
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 790295497
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c3103c7c0d0cf0f3c00c0c3cf0f3f3c
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3f33bc33ff343f23338cf3
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 793495497
noncomputable def c1670tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c003c30f033c
noncomputable def c1670tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0d03c7cf1ffc430d
noncomputable def c1670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1670tll c1670tlr
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f33fcccf33ccff33f3ccc333f3bfce3338fcdff343f2f33bc33
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tll_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tll.values = true := by
  decide +kernel
theorem c1670tlr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tlr.values = true := by
  decide +kernel
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1670tll c1670tlr (by decide +kernel) c1670tll_closed c1670tlr_closed
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 796695497
noncomputable def c1671tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf0c7f31f0f033c00c003c30f0f3c
noncomputable def c1671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbccd3f37fcd3c37f0dffc4c0df034ccd
noncomputable def c1671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1671tll c1671tlr
noncomputable def c1671trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38ccef338fce0c38f0e0038c0ef03bf0e
noncomputable def c1671trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3f0ccf33fccccf3
noncomputable def c1671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1671trl c1671trr
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1671t⟩
theorem c1671tll_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tll.values = true := by
  decide +kernel
theorem c1671tlr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tlr.values = true := by
  decide +kernel
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1671tll c1671tlr (by decide +kernel) c1671tll_closed c1671tlr_closed
theorem c1671trl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671trl.values = true := by
  decide +kernel
theorem c1671trr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671trr.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1671trl c1671trr (by decide +kernel) c1671trl_closed c1671trr_closed
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 806295497
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c3103c7c0d0cf0f3c00c0c3cf0f3f3c
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3f3fbc33ff343f233f8cf3
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 825495497
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdf037f0df3c7f3103c7ff1fcf033c3cf0c3c00c0330f0f3c31
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333cfc33fccfcf33ff8cfef3fbfcd0f34fcd0fcbffe
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 828695497
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334fcd03c7c0d3334f3cfcf3c3c00c0c3c0cf3c31
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fccffefffbcfe0fc8cfe0ffbc33
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 2063911217
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc00f00cc30e03380f30fc8ccd3f340f100c0c31303400e
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 14895911217
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e3f37fcd0fcbc0d3337c3100c3c3003c7ccd
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3f0ffcf30fccff3f3fbc333cfbf3e33f8cf3
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 2051135237
noncomputable def c1677tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303cc30f30f0ccfc33003ccf003000cc000c300300003300cc
noncomputable def c1677tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc8f3fdfcff403f2f03c433fd003c700f1303c733fd
noncomputable def c1677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c1677tll c1677tlr
noncomputable def c1677trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf0ff333fcfcff33cfcbf3f2f0fc833f2ccfc80ff3
noncomputable def c1677trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3ffcffff303f3fcfcf
noncomputable def c1677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1677trl c1677trr
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1677t⟩
theorem c1677tll_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tll.values = true := by
  decide +kernel
theorem c1677tlr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tlr.values = true := by
  decide +kernel
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c1677tll c1677tlr (by decide +kernel) c1677tll_closed c1677tlr_closed
theorem c1677trl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677trl.values = true := by
  decide +kernel
theorem c1677trr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677trr.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1677trl c1677trr (by decide +kernel) c1677trl_closed c1677trr_closed
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 3331135237
noncomputable def c1678tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f1303c4f0ccfc33000f1f003030cc000c300303003330cc
noncomputable def c1678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc8f3fdfcff403f2f0ff433fd00ff703fd30ff733fd
noncomputable def c1678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c1678tll c1678tlr
noncomputable def c1678trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf0ff333fcfcff33cfcbf3f2f0fc833f2ccfc80ff3
noncomputable def c1678trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3ffcffff303f3fcfcf
noncomputable def c1678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1678trl c1678trr
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1678t⟩
theorem c1678tll_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tll.values = true := by
  decide +kernel
theorem c1678tlr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tlr.values = true := by
  decide +kernel
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c1678tll c1678tlr (by decide +kernel) c1678tll_closed c1678tlr_closed
theorem c1678trl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trl.values = true := by
  decide +kernel
theorem c1678trr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trr.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1678trl c1678trr (by decide +kernel) c1678trl_closed c1678trr_closed
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 8451135237
noncomputable def c1679tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xcac0d3a1500413571580005564092ca000da4c8eb0036932868000a0cada0002831a280003000000000c00c280003003cc000283093c00cc14
noncomputable def c1679tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1dc937ecc40000031404fc9356cc47724d5b310fc937ecc4b2e4dfc6421755c729c24f7f1c9932b034e87ccac7e4ba32175fc729c
noncomputable def c1679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39684174436) c1679tll c1679tlr
noncomputable def c1679trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x314702000c591c0b2b1fc67b93e1c677755d8719ddd5ada0034ca40015c5941009c593c74f3000d329a1a0034ca6c8c34eb7d
noncomputable def c1679trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x93e7d61cb85d9f5872c02535563fcac4df8e8ec8d37e4af772c67d6c800051c903b280d37daa3ac34df6a3f2c67d6c800191c903
noncomputable def c1679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39664801074) c1679trl c1679trr
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 607211293) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 2 6 0x7f1571c674dfc594d50d30c5003000), (unpackWindows 15 2 6 0x7723f2cac8ebb28b237613e185dadaa1a24f3cc009000), c1679t⟩
theorem c1679tll_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tll.values = true := by
  decide +kernel
theorem c1679tlr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tlr.values = true := by
  decide +kernel
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39684174436) c1679tll c1679tlr (by decide +kernel) c1679tll_closed c1679tlr_closed
theorem c1679trl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679trl.values = true := by
  decide +kernel
theorem c1679trr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679trr.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39664801074) c1679trl c1679trr (by decide +kernel) c1679trl_closed c1679trr_closed
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 607211293) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 9731135237
noncomputable def c1680tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x151d80039348ee4000143009d8003914aab0000e4d1589000050c000000006031250000180dc9400006013b9000050c
noncomputable def c1680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd7dba9400000032810012019767400a8daf57c555401b70f000e8daffd8aaba36bff62aaa8daf57c
noncomputable def c1680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91536940092) c1680tll c1680tlr
noncomputable def c1680trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5554d7febd400035ffaf50554d7febd415535f6ec54ee4000daa63b900036a9aaa201b76f555535f6ec5
noncomputable def c1680trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaa236bedbd5550daf8e3001236bedbc0000ca7483aab001b5f2809d806d7ca547601b5f281550daf8e3
noncomputable def c1680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1680trl c1680trr
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479884682921) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdaf00da01940018000), (unpackWindows 13 3 5 0x2a3b02775562aaa80158ee49dc9589555155540aa80048000), c1680t⟩
theorem c1680tll_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tll.values = true := by
  decide +kernel
theorem c1680tlr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tlr.values = true := by
  decide +kernel
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91536940092) c1680tll c1680tlr (by decide +kernel) c1680tll_closed c1680tlr_closed
theorem c1680trl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trl.values = true := by
  decide +kernel
theorem c1680trr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trr.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1680trl c1680trr (by decide +kernel) c1680trl_closed c1680trr_closed
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479884682921) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 14851135237
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff733fdc03c7f3cc003c7c0f1fc333c0cc3c333000c000c30030f0030f3cc
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff0fffcfff3fffcf3fffc3fcff3f203fcfc3f200fcb03f23cfcbcff3
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 16131135237
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff400f1f03c4f0cc000c30030f0033f0cc
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3f2fcff403f23cfc80ff3
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 21251135237
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd0dafe5406b8d7d75139ae35f5d4406b801b6cf35cb0003934e472000e4d39ae006db3c0272000e451399000050c8e640001433325000018000000000602d250000180e5a4000143000035f5d24
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35c88dafae7e6b836be36c0048dafae70000329d20c09c806d7cae47201b5f281ae0daf8db00000194e0a39900036a9d72201b72f796900036a90000000ca040048065c9d4e64000daa75cb006d7ca
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3697175887444) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdaf00da01940018000), (unpackWindows 13 3 5 0x735c06b9ae6800d72390273ae5a3992732e5a5ae440048000), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3697175887444) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 22531135237
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x48065c9ddf3636bf9500000003281e6f801b6cf391c800393406f801b6cf000d8dafe540272000e451399000050c8e640001433325000018000000000602d250000180e5a400014337cb0003934
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37c88dafae7e6f836be36c0048dafae70000329d20c09c806d7cae47201b5f281be0daf8db00000194e081be35f5dc5e6f8d7d771639900036a9e5a4000daa539900036a9df2201b72f77cb006d7ca
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56581541) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdaf00da01940018000), (unpackWindows 13 3 5 0x737c06f9be6c00df2390273be5a3992732e5a5be440048000), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56581541) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 25091135237
noncomputable def c1685tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cc00f3300ccf0330f0ccc0033c00c000c300300003000cc
noncomputable def c1685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f1f03c4ffccfff3000f103f330fccf0f30f3ccfcf33cfcc
noncomputable def c1685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c1685tll c1685tlr
noncomputable def c1685trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f203fcf03f2f0fc8f3f2cfff7fffdccff7f3fd0fff403f2
noncomputable def c1685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc3fffcfffcffff03fff0ffff3fccfff3fffcfcfff
noncomputable def c1685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c1685trl c1685trr
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1685t⟩
theorem c1685tll_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tll.values = true := by
  decide +kernel
theorem c1685tlr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tlr.values = true := by
  decide +kernel
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c1685tll c1685tlr (by decide +kernel) c1685tll_closed c1685tlr_closed
theorem c1685trl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685trl.values = true := by
  decide +kernel
theorem c1685trr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685trr.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c1685trl c1685trr (by decide +kernel) c1685trl_closed c1685trr_closed
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
