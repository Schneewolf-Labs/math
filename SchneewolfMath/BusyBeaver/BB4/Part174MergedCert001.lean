import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part174
noncomputable def c1031M : Machine 4 := unpackMachine4 24797253217
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f43f1c0f733d3fc033100c0cf00fc00f1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfce030c03f3038f0ecff4cc23f08cce
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 24797333217
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e300c0c30034cc200c033103c700e
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 24797413217
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fcccecc38f0e300f00e00f4cc203c403003c03310fc4c0e
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 24797493217
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33f030ccc300fccc230380f100c03310c34f0e
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 24797573217
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfccc333380c300fcc0e0cf4cc203c403003c03310fc4f0e
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 24797765457
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cc23f08c0e03c4cf100c033c0cc4ff1
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00fcc3f3cfc0c3fc3bcceff383c3
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 24798565237
noncomputable def c1037tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x4208d95a3168005168c6e50145a3255998e064956523819205998e0644200145a32558001f503506638132058001f5014d8d340b00000003003500003c8053402102c350523813205948e064
noncomputable def c1037tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x35b52395c801532cd1a35b00050f801400080e5a001f6d65b9407db5900520b3469b96371b594208dc6d65682371b5914d00f6d05b9636568c0000031404000b1850114d8dc6d0508007db59
noncomputable def c1037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 96673879692) c1037tll c1037tlr
noncomputable def c1037trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x6e50148dbd08005236f5a00148dbc01598d3370008d32c5c01548d33714d0148dbc00132c60395b00051f800082c60395b66395ca56d48e57235b66395ca06d98e57281b00051f8000020b17
noncomputable def c1037trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x256d98d99735b663665e06d98d99781b523665e55998dc8335b523665e56d48d997350663720e05948dc83956523720db9636636f4208d98dbd68236636f350523720e05998dc83
noncomputable def c1037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22384370543) c1037trl c1037trr
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 139272447346) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 2 6 0x6635238d90148d34cb20b008000), (unpackWindows 12 2 6 0x6e55a042095b81b35b95681635014d005000), c1037t⟩
theorem c1037tll_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tll.values = true := by
  decide +kernel
theorem c1037tlr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tlr.values = true := by
  decide +kernel
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 96673879692) c1037tll c1037tlr (by decide +kernel) c1037tll_closed c1037tlr_closed
theorem c1037trl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037trl.values = true := by
  decide +kernel
theorem c1037trr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037trr.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22384370543) c1037trl c1037trr (by decide +kernel) c1037trl_closed c1037trr_closed
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 139272447346) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 24798565337
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf230380c3f03033100c000c30300f1
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 24798565377
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e030c0f100c3c0c0cc4cf2
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 24798565397
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c833103c7ccc00c3c0cfc33fcc
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c33038f0e030c03f
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 24798565537
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fc3ff3ffcfcf0cfc00c03f0f0f3cfc
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfce030c03f3038f0e0fc4cf23fc8cce
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 24798565577
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c38cce030c0f133cbf3c00c3c3c0cc4c0e
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 24798565597
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f0cc0e030c03f33c833103c7cfc00c3c3cfff0ff2
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 24798885217
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef038cf200c033103c4ff2
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f33bfce030c03f
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 24799045217
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc03ff0ffcff030cff230380f100c033133c83c3
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 24861125217
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c03f0c0803003c4c0e
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 24862581217
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd0033700cdc003700f100034c00dc00c4f0f0000c430f0000c0f030cc3c000f1
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f3030c003f0030c33320c03b00c3c0cc8303200cc8c3cd00f3703cd0cf34c332
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 24862661217
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c03f0cc83fdf0c8c0e33f40f1f0f4cf000c3c30f0c7cfd
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 24862725217
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef038ff100c00f133c4332
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f33bfce030c03f
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 25054245257
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f33cc0f3c3cfcf330080f1c3c7c0c00c0c0cc0c4c0e
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 25052965277
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccf303cf0f3f3cf0f1c00bc0c00c0c0c03c4c0e
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 25054085477
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30380f303c403030f3c02
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 25055685477
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f3338c0e3c38fcef3cbc32fcc8f3c00c0c3c03c7ff2
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 25052869497
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c334303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fcff333f0ccf333003cc330e0fc38300e3cf34ffcd0f038f033
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 25052949497
noncomputable def c1055tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff3fffcff3f033fcfcff030fcfc3f0303c000c3f0300fcf03cfc
noncomputable def c1055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33cfccf033003cc0cf30cf38f3ce3c3f7f0fd0c03bf3ce
noncomputable def c1055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1055tll c1055tlr
noncomputable def c1055trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcff3fffcfc30fffc0fc0f3f3ffcc003f3c0fc3f3f
noncomputable def c1055trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0f3fcfcffff3fcf3ff
noncomputable def c1055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3327) c1055trl c1055trr
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c1055t⟩
theorem c1055tll_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tll.values = true := by
  decide +kernel
theorem c1055tlr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tlr.values = true := by
  decide +kernel
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1055tll c1055tlr (by decide +kernel) c1055tll_closed c1055tlr_closed
theorem c1055trl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055trl.values = true := by
  decide +kernel
theorem c1055trr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055trr.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3327) c1055trl c1055trr (by decide +kernel) c1055trl_closed c1055trr_closed
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 25116981217
noncomputable def c1056tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034cf1f3c400dc0c40f100c303000c70f1
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b3cd3f37fcd3337ccdf0340cdc3343cd
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1056tll c1056tlr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f33fcfff333cfcf3f0380f3c3cc3f3
noncomputable def c1056trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tll.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tlr.values = true := by
  decide +kernel
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trl.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trr.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 25116989217
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccf303cf0f3f3cfc0dc00b0f100c00f13034c0e
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 25116997217
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33c7cf130340f100c303030c70f1
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ec0cfc02f334fcdff34c0e
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fffcc03fc0ff3f333cfcf30fccff3
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 25117021217
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d3334c0d3fc400d0c3403103c733000c3030c3c0cf1
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff0fcc03f30fff0ef33bc0e3c08c0e3c380f3
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 25118621217
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c40f10037cf000c3c30fcc3ff0
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038f0e03ccc323c34ccd3f34f32
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 25118629217
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cd0c0343c0d0f0c7fff00c0c400f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f003cc003f0fc383c0e0cc38003300038f3323fcc8f0323cf34ffcd3f0c8300e
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 25116893377
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f4c0e03cc0f100c3c30f030c3d
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 25116893577
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfce03cc03f3038f0e3cf4cfd3ff4cce
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 25117061217
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdf00bcfdf0f4cfd3ff4cf1f3c7c3100c303003c4c3d
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3f0380f300fc0ff
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 25117069217
noncomputable def c1065tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f10c0f400f13c3c4fcf1f0cc3c0f0000c3c030f30c3ccf0
noncomputable def c1065tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038300e3c03bf00e3c008fc020c3f43cfd0cff4f302
noncomputable def c1065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c1065tll c1065tlr
noncomputable def c1065trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3000fffcce003cc03f33c33bf0ceff038f30efcc38fcce
noncomputable def c1065trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc30ff033fc3cff0ccfcf33f3c0fc3c3f3f0fc00ff
noncomputable def c1065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c1065trl c1065trr
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1065t⟩
theorem c1065tll_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tll.values = true := by
  decide +kernel
theorem c1065tlr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tlr.values = true := by
  decide +kernel
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c1065tll c1065tlr (by decide +kernel) c1065tll_closed c1065tlr_closed
theorem c1065trl_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065trl.values = true := by
  decide +kernel
theorem c1065trr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065trr.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c1065trl c1065trr (by decide +kernel) c1065trl_closed c1065trr_closed
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 25118669217
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd3c3f400f10c0f43c3dfccc3f0f0000c3f030ff0c3fcf0
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038300e3c03bf00e3c0c8fc323f3f433fd3cff4f332
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3000fffcce003cc03f33c33bf0ceff038f30efcc38fcce
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc30ff033fc3cff0ccfcf33f3c0fc3c3f3f0fc00ff
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 25117077217
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0e33f4ffdf008cf1f3c7c3100c303003c4c3d
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 25118677217
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bcfd3ff7c3203c4c3d00c3c30f0c4cfd
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f03cc3f300fccff
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 25116933397
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd3038c3d3cf4cfd03c4cf100c00cc0f30ff1
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f300fcc3fff383333c3bf0ef3380f3
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 25116949217
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3c38cfd3ff4c0e3fc4c3d00c00f133c4f3d
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f300fcc3fff38333033bcce0f380f3
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 25502565477
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef0380f100c0cfc3ff03f2
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3f3f33bfce03cc03f
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part174
