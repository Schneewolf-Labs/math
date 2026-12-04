import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4017M : Machine 4 := unpackMachine4 1126236477
noncomputable def c4017tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f40ffd003c43fcccff300ff10cf3030cccc330300c000c33030cc03333cc
noncomputable def c4017tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf33f333ff833f303fccc0fe00ffb30f2300c830f2300f8c3fe
noncomputable def c4017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c4017tl c4017tr
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c4017t⟩
theorem c4017tl_closed : every (GhostNGram.checkLocal c4017M c4017S 2) c4017tl.values = true := by
  decide +kernel
theorem c4017tr_closed : every (GhostNGram.checkLocal c4017M c4017S 2) c4017tr.values = true := by
  decide +kernel
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 2) c4017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c4017tl c4017tr (by decide +kernel) c4017tl_closed c4017tr_closed
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 1190236477
noncomputable def c4018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103f70fd3330fcc00c0c3030300f1
noncomputable def c4018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3fe0fcf3f3c0fb0fe0fcb3f23fc83fe
noncomputable def c4018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4018tl c4018tr
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4018t⟩
theorem c4018tl_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018tl.values = true := by
  decide +kernel
theorem c4018tr_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018tr.values = true := by
  decide +kernel
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4018tl c4018tr (by decide +kernel) c4018tl_closed c4018tr_closed
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 1321316477
noncomputable def c4019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccf20ffb3fec3c4ccd00c0c0c03c7032
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4019t⟩
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019t.values = true := by
  decide +kernel
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 2601316477
noncomputable def c4020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fcff800f33c8ccdc0c83fe03340f1c3c4c0c00c0c3000c70cd
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4020t⟩
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  decide +kernel
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 3881316477
noncomputable def c4021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c830cd0cf3700320c0c400f1000c0f0300c03300f1
noncomputable def c4021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf03ffb0ffe3003c03fe0c3c833f2c00fb03fe
noncomputable def c4021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c4021tl c4021tr
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c4021t⟩
theorem c4021tl_closed : every (GhostNGram.checkLocal c4021M c4021S 2) c4021tl.values = true := by
  decide +kernel
theorem c4021tr_closed : every (GhostNGram.checkLocal c4021M c4021S 2) c4021tr.values = true := by
  decide +kernel
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 2) c4021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c4021tl c4021tr (by decide +kernel) c4021tl_closed c4021tr_closed
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 7721316477
noncomputable def c4022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03f03233c83fe03c40cd00c0c303030ccd
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4022t⟩
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  decide +kernel
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 9001316477
noncomputable def c4023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03233c83fe30c40f100c3c303030ccd
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4023t⟩
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  decide +kernel
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 14121316477
noncomputable def c4024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f0ffb03233cb3fec3370f10334c0c00c0c3003c4ccd
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4024t⟩
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024t.values = true := by
  decide +kernel
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 15401316477
noncomputable def c4025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffb03fc0c8cf20ff80f1c3c4c0c00c3c3030c4ccd
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4025t⟩
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 1) c4025t.values = true := by
  decide +kernel
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 21801316477
noncomputable def c4026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3ffbffef3cb03233c83fe3334cf1f3c7c0c00c0c0c03c7ccd
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4026t⟩
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  decide +kernel
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 23081316477
noncomputable def c4027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf20ff8ccd00c0c0c03c7032
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4027t⟩
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027t.values = true := by
  decide +kernel
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 1321356477
noncomputable def c4028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4c0c00c3c3003c0ccc
noncomputable def c4028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f3fe0c3f03e333703233c83fe
noncomputable def c4028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4028tl c4028tr
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4028t⟩
theorem c4028tl_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tl.values = true := by
  decide +kernel
theorem c4028tr_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tr.values = true := by
  decide +kernel
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4028tl c4028tr (by decide +kernel) c4028tl_closed c4028tr_closed
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 2601356477
noncomputable def c4029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccf20ff8ccd00c0c0c03c7032
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4029t⟩
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  decide +kernel
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 7721356477
noncomputable def c4030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff830fcfcb0f233c8ff2c0c8ccd3f34f0c00c0c0c03c7332
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4030t⟩
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030t.values = true := by
  decide +kernel
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 10281356477
noncomputable def c4031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8fcd00c80f100c0c0c3c30ccd
noncomputable def c4031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cff20ff83f203cb0f233cb3f2
noncomputable def c4031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4031tl c4031tr
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4031t⟩
theorem c4031tl_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031tl.values = true := by
  decide +kernel
theorem c4031tr_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031tr.values = true := by
  decide +kernel
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4031tl c4031tr (by decide +kernel) c4031tl_closed c4031tr_closed
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 15401356477
noncomputable def c4032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0c0cf030cf1
noncomputable def c4032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe33cbcf20ffbffe
noncomputable def c4032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4032tl c4032tr
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4032t⟩
theorem c4032tl_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tl.values = true := by
  decide +kernel
theorem c4032tr_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tr.values = true := by
  decide +kernel
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4032tl c4032tr (by decide +kernel) c4032tl_closed c4032tr_closed
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 20521356477
noncomputable def c4033tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a28795e992997800081c0150795e9900029e5740c000000006000001e57180000a0001031197800081c
noncomputable def c4033tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4532001df26996800792d2a32001df24006800792da528795e990000000328100012b8ca05196800792d
noncomputable def c4033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1188127144548) c4033tll c4033tlr
noncomputable def c4033trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x465e001d70914c80eb6bea53203adaf800280075a201500000e0b2f80000382000003ada58a8c80eb6be
noncomputable def c4033trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa53203caedca8c80f2bb7453203caede94a00f2cde015003cb378a8a00f2cde452803cb37800000f2bb7
noncomputable def c4033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2858166547906) c4033trl c4033trr
noncomputable def c4033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2838033889225) c4033tl c4033tr
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3cae03c80038000), (unpackWindows 11 3 5 0x14a6514c9519a5288a50a8a532f465e02a00028000), c4033t⟩
theorem c4033tll_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033tll.values = true := by
  decide +kernel
theorem c4033tlr_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033tlr.values = true := by
  decide +kernel
theorem c4033tl_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1188127144548) c4033tll c4033tlr (by decide +kernel) c4033tll_closed c4033tlr_closed
theorem c4033trl_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033trl.values = true := by
  decide +kernel
theorem c4033trr_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033trr.values = true := by
  decide +kernel
theorem c4033tr_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2858166547906) c4033trl c4033trr (by decide +kernel) c4033trl_closed c4033trr_closed
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2838033889225) c4033tl c4033tr (by decide +kernel) c4033tl_closed c4033tr_closed
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 21801356477
noncomputable def c4034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff833fcfcb0f233c8ff2c0c8ccd3f34f0c00c0c0c03c7332
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4034t⟩
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034t.values = true := by
  decide +kernel
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 1321396477
noncomputable def c4035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbcf2c0c8cf20ff8cfd33c7cf1f030030c0c0c0c03c7cfd
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4035t⟩
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035t.values = true := by
  decide +kernel
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 2601396477
noncomputable def c4036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f703100c0c3030300f1
noncomputable def c4036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffe303c3fec0c8cf2f3cb3fe
noncomputable def c4036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4036tl c4036tr
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4036t⟩
theorem c4036tl_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036tl.values = true := by
  decide +kernel
theorem c4036tr_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036tr.values = true := by
  decide +kernel
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4036tl c4036tr (by decide +kernel) c4036tl_closed c4036tr_closed
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 3881396477
noncomputable def c4037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc0ff3c83fe3ffbcfdc0c80f100c0c0c33f4cf2
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4037t⟩
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  decide +kernel
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 7721396477
noncomputable def c4038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf20ff8cfd00c0c0c03c7032
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4038t⟩
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038t.values = true := by
  decide +kernel
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 10281396477
noncomputable def c4039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbc3ef3c8c3e0ffb03233f7cfdf0c4030f0c0c0c03c4cf2
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4039t⟩
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  decide +kernel
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 14121396477
noncomputable def c4040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fe33cbcf23ff8cfdf3f4c0c00c3c3003c7032
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4040t⟩
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  decide +kernel
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 15401396477
noncomputable def c4041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ff8cf2f3c8ffef3f40f133f4c0c00c3c30f0c7032
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4041t⟩
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041t.values = true := by
  decide +kernel
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 20521396477
noncomputable def c4042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffbc3fc0fb03233c83fec3c4c3103c4c0c00c3c303330cfd
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4042t⟩
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  decide +kernel
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 21801396477
noncomputable def c4043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf20ff8cfd00c0c0c03c7032
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4043t⟩
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  decide +kernel
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 1321436477
noncomputable def c4044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83cfc0c8cf200f8c3103c4c0c00c3c300330cfd
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4044t⟩
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 1) c4044t.values = true := by
  decide +kernel
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
noncomputable def c4045M : Machine 4 := unpackMachine4 3881436477
noncomputable def c4045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf03f8cf200f83fe33f40f130f4c0c00c3c3030c7032
noncomputable def c4045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4045t⟩
theorem c4045t_closed : every (GhostNGram.checkLocal c4045M c4045S 1) c4045t.values = true := by
  decide +kernel
noncomputable def c4045 : VerifiedNonhalting4 := ⟨c4045M,
  GhostNGram.check_neverHalts c4045M c4045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4045t_closed)⟩
noncomputable def c4046M : Machine 4 := unpackMachine4 7721436477
noncomputable def c4046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc83fe33cb332c3cb3f23ff40f133f4c0c00c03303c33032
noncomputable def c4046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4046t⟩
theorem c4046t_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046t.values = true := by
  decide +kernel
noncomputable def c4046 : VerifiedNonhalting4 := ⟨c4046M,
  GhostNGram.check_neverHalts c4046M c4046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4046t_closed)⟩
noncomputable def c4047M : Machine 4 := unpackMachine4 10281436477
noncomputable def c4047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ffdc0c80f100c0c0c3c30cfd
noncomputable def c4047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff20ff83f203cb0f233cb3f2
noncomputable def c4047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4047tl c4047tr
noncomputable def c4047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4047t⟩
theorem c4047tl_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047tl.values = true := by
  decide +kernel
theorem c4047tr_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047tr.values = true := by
  decide +kernel
theorem c4047t_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4047tl c4047tr (by decide +kernel) c4047tl_closed c4047tr_closed
noncomputable def c4047 : VerifiedNonhalting4 := ⟨c4047M,
  GhostNGram.check_neverHalts c4047M c4047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4047t_closed)⟩
noncomputable def c4048M : Machine 4 := unpackMachine4 14121436477
noncomputable def c4048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffcff83ffc0fb03233c83fec3c4c3103c4c0c00c3c303330cfd
noncomputable def c4048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4048t⟩
theorem c4048t_closed : every (GhostNGram.checkLocal c4048M c4048S 1) c4048t.values = true := by
  decide +kernel
noncomputable def c4048 : VerifiedNonhalting4 := ⟨c4048M,
  GhostNGram.check_neverHalts c4048M c4048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4048t_closed)⟩
noncomputable def c4049M : Machine 4 := unpackMachine4 16681436477
noncomputable def c4049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8cfdf3f7032f0c40f100c3c303033c3d
noncomputable def c4049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffe33fbcfe0ff8cff
noncomputable def c4049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4049tl c4049tr
noncomputable def c4049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4049t⟩
theorem c4049tl_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tl.values = true := by
  decide +kernel
theorem c4049tr_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tr.values = true := by
  decide +kernel
theorem c4049t_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4049tl c4049tr (by decide +kernel) c4049tl_closed c4049tr_closed
noncomputable def c4049 : VerifiedNonhalting4 := ⟨c4049M,
  GhostNGram.check_neverHalts c4049M c4049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4049t_closed)⟩
noncomputable def c4050M : Machine 4 := unpackMachine4 21801436477
noncomputable def c4050tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330310cf30f3ccfcf30f0cc000c0f0300c033f0cc
noncomputable def c4050tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc7f3f10cfc733f13cfc40ff1
noncomputable def c4050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4050tll c4050tlr
noncomputable def c4050trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fb30f2f00f8c032cc0f430fdcc3f430f2
noncomputable def c4050trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ffc03ff30ffcc0ff00ff8c3fef0ffbc0ff
noncomputable def c4050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c4050trl c4050trr
noncomputable def c4050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c4050tl c4050tr
noncomputable def c4050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4050t⟩
theorem c4050tll_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050tll.values = true := by
  decide +kernel
theorem c4050tlr_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050tlr.values = true := by
  decide +kernel
theorem c4050tl_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4050tll c4050tlr (by decide +kernel) c4050tll_closed c4050tlr_closed
theorem c4050trl_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050trl.values = true := by
  decide +kernel
theorem c4050trr_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050trr.values = true := by
  decide +kernel
theorem c4050tr_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c4050trl c4050trr (by decide +kernel) c4050trl_closed c4050trr_closed
theorem c4050t_closed : every (GhostNGram.checkLocal c4050M c4050S 2) c4050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c4050tl c4050tr (by decide +kernel) c4050tl_closed c4050tr_closed
noncomputable def c4050 : VerifiedNonhalting4 := ⟨c4050M,
  GhostNGram.check_neverHalts c4050M c4050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4050t_closed)⟩
noncomputable def c4051M : Machine 4 := unpackMachine4 2607692477
noncomputable def c4051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccf20ffb3fec3c700d00c0c0c03c7032
noncomputable def c4051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4051t⟩
theorem c4051t_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051t.values = true := by
  decide +kernel
noncomputable def c4051 : VerifiedNonhalting4 := ⟨c4051M,
  GhostNGram.check_neverHalts c4051M c4051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4051t_closed)⟩
noncomputable def c4052M : Machine 4 := unpackMachine4 2607700477
noncomputable def c4052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf0ffb3fec0c80cdc334cf200340f1c3c4c0c00c0c3000c700d
noncomputable def c4052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4052t⟩
theorem c4052t_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052t.values = true := by
  decide +kernel
noncomputable def c4052 : VerifiedNonhalting4 := ⟨c4052M,
  GhostNGram.check_neverHalts c4052M c4052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4052t_closed)⟩
noncomputable def c4053M : Machine 4 := unpackMachine4 2607732477
noncomputable def c4053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c03730d3cc0c0c00c0c300cc0f0c
noncomputable def c4053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff20ff8ccfc3c8cf2cf37032cccb3f2
noncomputable def c4053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4053tl c4053tr
noncomputable def c4053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4053t⟩
theorem c4053tl_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053tl.values = true := by
  decide +kernel
theorem c4053tr_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053tr.values = true := by
  decide +kernel
theorem c4053t_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4053tl c4053tr (by decide +kernel) c4053tl_closed c4053tr_closed
noncomputable def c4053 : VerifiedNonhalting4 := ⟨c4053M,
  GhostNGram.check_neverHalts c4053M c4053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4053t_closed)⟩
noncomputable def c4054M : Machine 4 := unpackMachine4 2607740477
noncomputable def c4054tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c4054tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034f3103c4c313030f0c00c4331
noncomputable def c4054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c4054tll c4054tlr
noncomputable def c4054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3fe333f3f2c3c8cf23fcb032cf34fcd333730d03370cd0f37332
noncomputable def c4054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c4054tl c4054tr
noncomputable def c4054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4054t⟩
theorem c4054tll_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054tll.values = true := by
  decide +kernel
theorem c4054tlr_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054tlr.values = true := by
  decide +kernel
theorem c4054tl_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c4054tll c4054tlr (by decide +kernel) c4054tll_closed c4054tlr_closed
theorem c4054tr_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054tr.values = true := by
  decide +kernel
theorem c4054t_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c4054tl c4054tr (by decide +kernel) c4054tl_closed c4054tr_closed
noncomputable def c4054 : VerifiedNonhalting4 := ⟨c4054M,
  GhostNGram.check_neverHalts c4054M c4054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4054t_closed)⟩
noncomputable def c4055M : Machine 4 := unpackMachine4 2607748477
noncomputable def c4055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccb33320c0c8c0cd300cb3032303c4c031003c4300c000c33030cc030c00d
noncomputable def c4055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33c330f0c03f300fccc3cccfe00ff8c0fecc3c800fe033f8c3fe
noncomputable def c4055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c4055tl c4055tr
noncomputable def c4055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c4055t⟩
theorem c4055tl_closed : every (GhostNGram.checkLocal c4055M c4055S 2) c4055tl.values = true := by
  decide +kernel
theorem c4055tr_closed : every (GhostNGram.checkLocal c4055M c4055S 2) c4055tr.values = true := by
  decide +kernel
theorem c4055t_closed : every (GhostNGram.checkLocal c4055M c4055S 2) c4055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c4055tl c4055tr (by decide +kernel) c4055tl_closed c4055tr_closed
noncomputable def c4055 : VerifiedNonhalting4 := ⟨c4055M,
  GhostNGram.check_neverHalts c4055M c4055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4055t_closed)⟩
noncomputable def c4056M : Machine 4 := unpackMachine4 2607772477
noncomputable def c4056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe333ccf2c3f70320ffb0f1c0f4c0c00c0c3003c40fd
noncomputable def c4056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4056t⟩
theorem c4056t_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056t.values = true := by
  decide +kernel
noncomputable def c4056 : VerifiedNonhalting4 := ⟨c4056M,
  GhostNGram.check_neverHalts c4056M c4056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4056t_closed)⟩
noncomputable def c4057M : Machine 4 := unpackMachine4 2607780477
noncomputable def c4057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f1c0f7c3d30c7c3100c3c3030300f1
noncomputable def c4057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3ffbffe333c3fec0c8cf2f3cb3fe
noncomputable def c4057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4057tl c4057tr
noncomputable def c4057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4057t⟩
theorem c4057tl_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tl.values = true := by
  decide +kernel
theorem c4057tr_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tr.values = true := by
  decide +kernel
theorem c4057t_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4057tl c4057tr (by decide +kernel) c4057tl_closed c4057tr_closed
noncomputable def c4057 : VerifiedNonhalting4 := ⟨c4057M,
  GhostNGram.check_neverHalts c4057M c4057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4057t_closed)⟩
noncomputable def c4058M : Machine 4 := unpackMachine4 2607812477
noncomputable def c4058tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f400f103fc43fcc0c03033cc300c43ff0ccfc00ff0cc3c00030cc0c030f00cfc33ff0
noncomputable def c4058tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f30cfccf3f300f30ff8cffe0c33cc0fe0c3cb30f233ff403fd30ff40ffd300c803fe
noncomputable def c4058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c4058tl c4058tr
noncomputable def c4058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c4058t⟩
theorem c4058tl_closed : every (GhostNGram.checkLocal c4058M c4058S 2) c4058tl.values = true := by
  decide +kernel
theorem c4058tr_closed : every (GhostNGram.checkLocal c4058M c4058S 2) c4058tr.values = true := by
  decide +kernel
theorem c4058t_closed : every (GhostNGram.checkLocal c4058M c4058S 2) c4058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c4058tl c4058tr (by decide +kernel) c4058tl_closed c4058tr_closed
noncomputable def c4058 : VerifiedNonhalting4 := ⟨c4058M,
  GhostNGram.check_neverHalts c4058M c4058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4058t_closed)⟩
noncomputable def c4059M : Machine 4 := unpackMachine4 2607820477
noncomputable def c4059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffff8ccf0ff8cf2f3c8ffec0f4cf1f3c7c0c00c0c0c03c7032
noncomputable def c4059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4059t⟩
theorem c4059t_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059t.values = true := by
  decide +kernel
noncomputable def c4059 : VerifiedNonhalting4 := ⟨c4059M,
  GhostNGram.check_neverHalts c4059M c4059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4059t_closed)⟩
noncomputable def c4060M : Machine 4 := unpackMachine4 2607828477
noncomputable def c4060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf20ffb03d00c0c0c03c7032
noncomputable def c4060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4060t⟩
theorem c4060t_closed : every (GhostNGram.checkLocal c4060M c4060S 1) c4060t.values = true := by
  decide +kernel
noncomputable def c4060 : VerifiedNonhalting4 := ⟨c4060M,
  GhostNGram.check_neverHalts c4060M c4060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4060t_closed)⟩
noncomputable def c4061M : Machine 4 := unpackMachine4 5551684477
noncomputable def c4061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cf1f3c7c0c00c303030300f1
noncomputable def c4061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cffef3c83fecffbffe
noncomputable def c4061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4061tl c4061tr
noncomputable def c4061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4061t⟩
theorem c4061tl_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061tl.values = true := by
  decide +kernel
theorem c4061tr_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061tr.values = true := by
  decide +kernel
theorem c4061t_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4061tl c4061tr (by decide +kernel) c4061tl_closed c4061tr_closed
noncomputable def c4061 : VerifiedNonhalting4 := ⟨c4061M,
  GhostNGram.check_neverHalts c4061M c4061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4061t_closed)⟩
noncomputable def c4062M : Machine 4 := unpackMachine4 6191684477
noncomputable def c4062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f133300ccc3330f000c00f03033ccc
noncomputable def c4062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc33fff8033c03c3fecff803e33cbcf2c0f8ffe
noncomputable def c4062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4062tl c4062tr
noncomputable def c4062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4062t⟩
theorem c4062tl_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062tl.values = true := by
  decide +kernel
theorem c4062tr_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062tr.values = true := by
  decide +kernel
theorem c4062t_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4062tl c4062tr (by decide +kernel) c4062tl_closed c4062tr_closed
noncomputable def c4062 : VerifiedNonhalting4 := ⟨c4062M,
  GhostNGram.check_neverHalts c4062M c4062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4062t_closed)⟩
noncomputable def c4063M : Machine 4 := unpackMachine4 6255684477
noncomputable def c4063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333c3fecff8033c3c703200c0c0c03c4cf2
noncomputable def c4063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4063t⟩
theorem c4063t_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063t.values = true := by
  decide +kernel
noncomputable def c4063 : VerifiedNonhalting4 := ⟨c4063M,
  GhostNGram.check_neverHalts c4063M c4063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4063t_closed)⟩
noncomputable def c4064M : Machine 4 := unpackMachine4 9007700477
noncomputable def c4064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf20ff830d00c0c0c03c7032
noncomputable def c4064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4064t⟩
theorem c4064t_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064t.values = true := by
  decide +kernel
noncomputable def c4064 : VerifiedNonhalting4 := ⟨c4064M,
  GhostNGram.check_neverHalts c4064M c4064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4064t_closed)⟩
noncomputable def c4065M : Machine 4 := unpackMachine4 9007732477
noncomputable def c4065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3fc8cf2cfc83feccc830dc0c8f0c00c0c0c03c70f2
noncomputable def c4065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4065t⟩
theorem c4065t_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065t.values = true := by
  decide +kernel
noncomputable def c4065 : VerifiedNonhalting4 := ⟨c4065M,
  GhostNGram.check_neverHalts c4065M c4065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4065t_closed)⟩
noncomputable def c4066M : Machine 4 := unpackMachine4 9007748477
noncomputable def c4066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8032c0c80f100c0c0c3c3030d
noncomputable def c4066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3fe333f3f2c3c8cf20fc8ff2
noncomputable def c4066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4066tl c4066tr
noncomputable def c4066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4066t⟩
theorem c4066tl_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066tl.values = true := by
  decide +kernel
theorem c4066tr_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066tr.values = true := by
  decide +kernel
theorem c4066t_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4066tl c4066tr (by decide +kernel) c4066tl_closed c4066tr_closed
noncomputable def c4066 : VerifiedNonhalting4 := ⟨c4066M,
  GhostNGram.check_neverHalts c4066M c4066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4066t_closed)⟩
noncomputable def c4067M : Machine 4 := unpackMachine4 9007780477
noncomputable def c4067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7cf10cf40f100c0c0cf030cf1
noncomputable def c4067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333c3fec0c8cf2f3c8ffe
noncomputable def c4067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c4067tl c4067tr
noncomputable def c4067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4067t⟩
theorem c4067tl_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067tl.values = true := by
  decide +kernel
theorem c4067tr_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067tr.values = true := by
  decide +kernel
theorem c4067t_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c4067tl c4067tr (by decide +kernel) c4067tl_closed c4067tr_closed
noncomputable def c4067 : VerifiedNonhalting4 := ⟨c4067M,
  GhostNGram.check_neverHalts c4067M c4067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4067t_closed)⟩
noncomputable def c4068M : Machine 4 := unpackMachine4 9007820477
noncomputable def c4068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3fc8cf2cfc83feccc833dc0c8f0c00c0c0c03c70f2
noncomputable def c4068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4068t⟩
theorem c4068t_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068t.values = true := by
  decide +kernel
noncomputable def c4068 : VerifiedNonhalting4 := ⟨c4068M,
  GhostNGram.check_neverHalts c4068M c4068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4068t_closed)⟩
noncomputable def c4069M : Machine 4 := unpackMachine4 10991684477
noncomputable def c4069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8cf2f3c80f100c0c0cf033032
noncomputable def c4069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fffefcf83fe3ff8cf3
noncomputable def c4069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4069tl c4069tr
noncomputable def c4069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4069t⟩
theorem c4069tl_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tl.values = true := by
  decide +kernel
theorem c4069tr_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tr.values = true := by
  decide +kernel
theorem c4069t_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4069tl c4069tr (by decide +kernel) c4069tl_closed c4069tr_closed
noncomputable def c4069 : VerifiedNonhalting4 := ⟨c4069M,
  GhostNGram.check_neverHalts c4069M c4069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4069t_closed)⟩
noncomputable def c4070M : Machine 4 := unpackMachine4 11951684477
noncomputable def c4070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf0ffb3f23fc8003c3cb032ccc8f0c00c0c0c03c4cf2
noncomputable def c4070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4070t⟩
theorem c4070t_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070t.values = true := by
  decide +kernel
noncomputable def c4070 : VerifiedNonhalting4 := ⟨c4070M,
  GhostNGram.check_neverHalts c4070M c4070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4070t_closed)⟩
noncomputable def c4071M : Machine 4 := unpackMachine4 12591684477
noncomputable def c4071tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3df6d4d4d1587db535342bdf6d4d4d14f7db535347bdf6d4d4d0057db535342a9f6d4d4d0002800050c000000006000005b49180000b6d25431ea7db53534
noncomputable def c4071tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x158c0009c74c63000271d1eac5b536e056316d4db8318c5b536e07bd56d4db830f55b536e001556d4db80af55b536e053d56d4db80aac5b536e0
noncomputable def c4071tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3403723126068) c4071tlll c4071tllr
noncomputable def c4071tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaf51edfc7453d47b7f1d1ef502dfc74c3d40b7f1d00551edfc7401540b7f1d0af502dfc747ab0007f1d0aac00ffc747ab003ff1d14f502dfc74
noncomputable def c4071tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef7ea6d7a9c3dfa9b5ea5ea7ea6d7a92bdfa9b5ea54f7ea6d7a9000ba9b5ea4057ea6d7a9c3d47b7f1d000000032810001a48ca04aa7ea6d7a9
noncomputable def c4071tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127383362676) c4071tlrl c4071tlrr
noncomputable def c4071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365795956) c4071tll c4071tlr
noncomputable def c4071trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x318c6a6d7e101540000e08aac6a6d7e17ab1a9b5f8558c6a6d7e153d5a9b5f85ef56a6d7e1c61fa9b5ea40556a6d7e12bd5a9b5f870f56a6d7e1
noncomputable def c4071trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14f51edaece7bd47b6bb39ef502daecec3d40b6bb38af51edaece000a001e2a8af502daecec6300003a9805502daea601547b6ba994f502daece
noncomputable def c4071trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 989846) c4071trll c4071trlr
noncomputable def c4071trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8007b47000003db55f18e800048300007b6920f18e8000b1f7ab0005bbf8aac00f6efe56300003bf958c0007efe2ab0005bbf9eac00f6efe
noncomputable def c4071trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x158c0016d77c630005b5ddeae8016feb2aba03dbfadeae80f6feb56300b6a78f18c02da9e3563a001ff6caac02da9e37ab00b6a78caae8016feb
noncomputable def c4071trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1481361067995) c4071trrl c4071trrr
noncomputable def c4071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3364333924046) c4071trl c4071trr
noncomputable def c4071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479593613225) c4071tl c4071tr
noncomputable def c4071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3db40b6807b0016b6a76d240038000), (unpackWindows 20 3 5 0xc630ac61eac1558c61eac3f0f7bdef53de57bdea7954f015f87a9ef529ea2bd402a80028000), c4071t⟩
theorem c4071tlll_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tlll.values = true := by
  decide +kernel
theorem c4071tllr_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tllr.values = true := by
  decide +kernel
theorem c4071tll_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3403723126068) c4071tlll c4071tllr (by decide +kernel) c4071tlll_closed c4071tllr_closed
theorem c4071tlrl_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tlrl.values = true := by
  decide +kernel
theorem c4071tlrr_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tlrr.values = true := by
  decide +kernel
theorem c4071tlr_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127383362676) c4071tlrl c4071tlrr (by decide +kernel) c4071tlrl_closed c4071tlrr_closed
theorem c4071tl_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365795956) c4071tll c4071tlr (by decide +kernel) c4071tll_closed c4071tlr_closed
theorem c4071trll_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071trll.values = true := by
  decide +kernel
theorem c4071trlr_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071trlr.values = true := by
  decide +kernel
theorem c4071trl_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 989846) c4071trll c4071trlr (by decide +kernel) c4071trll_closed c4071trlr_closed
theorem c4071trrl_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071trrl.values = true := by
  decide +kernel
theorem c4071trrr_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071trrr.values = true := by
  decide +kernel
theorem c4071trr_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1481361067995) c4071trrl c4071trrr (by decide +kernel) c4071trrl_closed c4071trrr_closed
theorem c4071tr_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3364333924046) c4071trl c4071trr (by decide +kernel) c4071trl_closed c4071trr_closed
theorem c4071t_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479593613225) c4071tl c4071tr (by decide +kernel) c4071tl_closed c4071tr_closed
noncomputable def c4071 : VerifiedNonhalting4 := ⟨c4071M,
  GhostNGram.check_neverHalts c4071M c4071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4071t_closed)⟩
noncomputable def c4072M : Machine 4 := unpackMachine4 12655684477
noncomputable def c4072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf0ffb3f23fc8033c3cb032ccc8f0c00c0c0c03c4cf2
noncomputable def c4072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4072t⟩
theorem c4072t_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072t.values = true := by
  decide +kernel
noncomputable def c4072 : VerifiedNonhalting4 := ⟨c4072M,
  GhostNGram.check_neverHalts c4072M c4072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4072t_closed)⟩
noncomputable def c4073M : Machine 4 := unpackMachine4 14127684477
noncomputable def c4073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffb03233cbc0c00c0c0c03c7cf2
noncomputable def c4073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4073t⟩
theorem c4073t_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073t.values = true := by
  decide +kernel
noncomputable def c4073 : VerifiedNonhalting4 := ⟨c4073M,
  GhostNGram.check_neverHalts c4073M c4073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4073t_closed)⟩
noncomputable def c4074M : Machine 4 := unpackMachine4 15407692477
noncomputable def c4074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe33cbcf23ffbc0d33c7cf1f030030c0c0c0c03c7032
noncomputable def c4074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4074t⟩
theorem c4074t_closed : every (GhostNGram.checkLocal c4074M c4074S 1) c4074t.values = true := by
  decide +kernel
noncomputable def c4074 : VerifiedNonhalting4 := ⟨c4074M,
  GhostNGram.check_neverHalts c4074M c4074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4074t_closed)⟩
noncomputable def c4075M : Machine 4 := unpackMachine4 15407700477
noncomputable def c4075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f10037c0d00c703100c0c3030300f1
noncomputable def c4075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3fec0c8cf2f3cb3fe
noncomputable def c4075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4075tl c4075tr
noncomputable def c4075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4075t⟩
theorem c4075tl_closed : every (GhostNGram.checkLocal c4075M c4075S 1) c4075tl.values = true := by
  decide +kernel
theorem c4075tr_closed : every (GhostNGram.checkLocal c4075M c4075S 1) c4075tr.values = true := by
  decide +kernel
theorem c4075t_closed : every (GhostNGram.checkLocal c4075M c4075S 1) c4075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4075tl c4075tr (by decide +kernel) c4075tl_closed c4075tr_closed
noncomputable def c4075 : VerifiedNonhalting4 := ⟨c4075M,
  GhostNGram.check_neverHalts c4075M c4075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4075t_closed)⟩
noncomputable def c4076M : Machine 4 := unpackMachine4 15407708477
noncomputable def c4076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffb03233c80f100c0c0cf037cf2
noncomputable def c4076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4076t⟩
theorem c4076t_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076t.values = true := by
  decide +kernel
noncomputable def c4076 : VerifiedNonhalting4 := ⟨c4076M,
  GhostNGram.check_neverHalts c4076M c4076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4076t_closed)⟩
noncomputable def c4077M : Machine 4 := unpackMachine4 15407732477
noncomputable def c4077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf20ffbc0d00c0c0c03c7032
noncomputable def c4077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4077t⟩
theorem c4077t_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077t.values = true := by
  decide +kernel
noncomputable def c4077 : VerifiedNonhalting4 := ⟨c4077M,
  GhostNGram.check_neverHalts c4077M c4077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4077t_closed)⟩
noncomputable def c4078M : Machine 4 := unpackMachine4 15407740477
noncomputable def c4078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0d003433103c4c0d3c30ff03030f3000c0c3033c0031
noncomputable def c4078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcff233cb3f20ffb032ccc83cd0337ccdff370f2
noncomputable def c4078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4078tl c4078tr
noncomputable def c4078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4078t⟩
theorem c4078tl_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078tl.values = true := by
  decide +kernel
theorem c4078tr_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078tr.values = true := by
  decide +kernel
theorem c4078t_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4078tl c4078tr (by decide +kernel) c4078tl_closed c4078tr_closed
noncomputable def c4078 : VerifiedNonhalting4 := ⟨c4078M,
  GhostNGram.check_neverHalts c4078M c4078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4078t_closed)⟩
noncomputable def c4079M : Machine 4 := unpackMachine4 15407756477
noncomputable def c4079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337032f3c7c0d3337c3103c4c0c00c3c30f030cf1
noncomputable def c4079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc33f3cfff3ffff8c3ff3c83fe3ffbc3f
noncomputable def c4079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4079tl c4079tr
noncomputable def c4079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4079t⟩
theorem c4079tl_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079tl.values = true := by
  decide +kernel
theorem c4079tr_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079tr.values = true := by
  decide +kernel
theorem c4079t_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4079tl c4079tr (by decide +kernel) c4079tl_closed c4079tr_closed
noncomputable def c4079 : VerifiedNonhalting4 := ⟨c4079M,
  GhostNGram.check_neverHalts c4079M c4079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4079t_closed)⟩
noncomputable def c4080M : Machine 4 := unpackMachine4 15407772477
noncomputable def c4080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe33cbcf23ffbcfdf0f4cfdf030030f0c0c0c03c7032
noncomputable def c4080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4080t⟩
theorem c4080t_closed : every (GhostNGram.checkLocal c4080M c4080S 1) c4080t.values = true := by
  decide +kernel
noncomputable def c4080 : VerifiedNonhalting4 := ⟨c4080M,
  GhostNGram.check_neverHalts c4080M c4080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4080t_closed)⟩
noncomputable def c4081M : Machine 4 := unpackMachine4 15407780477
noncomputable def c4081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe33cbcf23ffbcfdf0f4cfdf0c4030f0c0c0c03c7032
noncomputable def c4081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4081t⟩
theorem c4081t_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081t.values = true := by
  decide +kernel
noncomputable def c4081 : VerifiedNonhalting4 := ⟨c4081M,
  GhostNGram.check_neverHalts c4081M c4081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4081t_closed)⟩
noncomputable def c4082M : Machine 4 := unpackMachine4 15407820477
noncomputable def c4082tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff13ff33ffcc3c0c4f3ccfcf30300c000c3f0300cf303fcc
noncomputable def c4082tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff433fdfc3f403fd30ff430fdcc3f7fff1cffc4fff13c0f4f0fd
noncomputable def c4082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c4082tll c4082tlr
noncomputable def c4082trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cb30f23fff7fffd300cbcffd0fff40ffd3cff7f3fd33ff73ffd
noncomputable def c4082trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ffcffff303f0c3ff30fff0ff8cffef03f803fe30ffbcffe
noncomputable def c4082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c4082trl c4082trr
noncomputable def c4082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c4082tl c4082tr
noncomputable def c4082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4082t⟩
theorem c4082tll_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tll.values = true := by
  decide +kernel
theorem c4082tlr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tlr.values = true := by
  decide +kernel
theorem c4082tl_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c4082tll c4082tlr (by decide +kernel) c4082tll_closed c4082tlr_closed
theorem c4082trl_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082trl.values = true := by
  decide +kernel
theorem c4082trr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082trr.values = true := by
  decide +kernel
theorem c4082tr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c4082trl c4082trr (by decide +kernel) c4082trl_closed c4082trr_closed
theorem c4082t_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c4082tl c4082tr (by decide +kernel) c4082tl_closed c4082tr_closed
noncomputable def c4082 : VerifiedNonhalting4 := ⟨c4082M,
  GhostNGram.check_neverHalts c4082M c4082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4082t_closed)⟩
noncomputable def c4083M : Machine 4 := unpackMachine4 15407828477
noncomputable def c4083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f7c3100c3c3030300f1
noncomputable def c4083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffffbc3f33fc3fef3c8cfef3f8ffe
noncomputable def c4083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4083tl c4083tr
noncomputable def c4083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4083t⟩
theorem c4083tl_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083tl.values = true := by
  decide +kernel
theorem c4083tr_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083tr.values = true := by
  decide +kernel
theorem c4083t_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4083tl c4083tr (by decide +kernel) c4083tl_closed c4083tr_closed
noncomputable def c4083 : VerifiedNonhalting4 := ⟨c4083M,
  GhostNGram.check_neverHalts c4083M c4083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4083t_closed)⟩
noncomputable def c4084M : Machine 4 := unpackMachine4 15407836477
noncomputable def c4084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf20ffbc3d00c0c0c03c7032
noncomputable def c4084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4084t⟩
theorem c4084t_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084t.values = true := by
  decide +kernel
noncomputable def c4084 : VerifiedNonhalting4 := ⟨c4084M,
  GhostNGram.check_neverHalts c4084M c4084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4084t_closed)⟩
noncomputable def c4085M : Machine 4 := unpackMachine4 20783684477
noncomputable def c4085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cf300f1c3c70cc00c0c0c03303cc
noncomputable def c4085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc00cc0330ff3fe00f80fe0ff8003
noncomputable def c4085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4085tl c4085tr
noncomputable def c4085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4085t⟩
theorem c4085tl_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085tl.values = true := by
  decide +kernel
theorem c4085tr_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085tr.values = true := by
  decide +kernel
theorem c4085t_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4085tl c4085tr (by decide +kernel) c4085tl_closed c4085tr_closed
noncomputable def c4085 : VerifiedNonhalting4 := ⟨c4085M,
  GhostNGram.check_neverHalts c4085M c4085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4085t_closed)⟩
noncomputable def c4086M : Machine 4 := unpackMachine4 21743684477
noncomputable def c4086tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3303ccc0330c0ccf0333c3f00c03303f0000c003f030fc000cc
noncomputable def c4086tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff1f3fc700f103fc70ff13cf33f3ccf0f3033ccccf3000f1
noncomputable def c4086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c4086tll c4086tlr
noncomputable def c4086trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fe303f8003ec00f800fe300c830f2cffc4fff1fffc730f2
noncomputable def c4086trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffcc3ff303f003ff00fff0ff8303300ffb03fe30ff8303f
noncomputable def c4086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c4086trl c4086trr
noncomputable def c4086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c4086tl c4086tr
noncomputable def c4086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4086t⟩
theorem c4086tll_closed : every (GhostNGram.checkLocal c4086M c4086S 2) c4086tll.values = true := by
  decide +kernel
theorem c4086tlr_closed : every (GhostNGram.checkLocal c4086M c4086S 2) c4086tlr.values = true := by
  decide +kernel
theorem c4086tl_closed : every (GhostNGram.checkLocal c4086M c4086S 2) c4086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c4086tll c4086tlr (by decide +kernel) c4086tll_closed c4086tlr_closed
theorem c4086trl_closed : every (GhostNGram.checkLocal c4086M c4086S 2) c4086trl.values = true := by
  decide +kernel
theorem c4086trr_closed : every (GhostNGram.checkLocal c4086M c4086S 2) c4086trr.values = true := by
  decide +kernel
theorem c4086tr_closed : every (GhostNGram.checkLocal c4086M c4086S 2) c4086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c4086trl c4086trr (by decide +kernel) c4086trl_closed c4086trr_closed
theorem c4086t_closed : every (GhostNGram.checkLocal c4086M c4086S 2) c4086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c4086tl c4086tr (by decide +kernel) c4086tl_closed c4086tr_closed
noncomputable def c4086 : VerifiedNonhalting4 := ⟨c4086M,
  GhostNGram.check_neverHalts c4086M c4086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4086t_closed)⟩
noncomputable def c4087M : Machine 4 := unpackMachine4 21807700477
noncomputable def c4087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8cff0f3703233c80f10034c0c00c0c3000c40cd
noncomputable def c4087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4087t⟩
theorem c4087t_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087t.values = true := by
  decide +kernel
noncomputable def c4087 : VerifiedNonhalting4 := ⟨c4087M,
  GhostNGram.check_neverHalts c4087M c4087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4087t_closed)⟩
noncomputable def c4088M : Machine 4 := unpackMachine4 21807732477
noncomputable def c4088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0ff8cffcfcb0f233c8ff2c0c80f10f34c0c00c03303c33332
noncomputable def c4088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4088t⟩
theorem c4088t_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088t.values = true := by
  decide +kernel
noncomputable def c4088 : VerifiedNonhalting4 := ⟨c4088M,
  GhostNGram.check_neverHalts c4088M c4088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4088t_closed)⟩
noncomputable def c4089M : Machine 4 := unpackMachine4 21807748477
noncomputable def c4089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320cc80f100c0c0c3c303cd
noncomputable def c4089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3fe33ff3f2c3c8cf20fc8ff2
noncomputable def c4089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4089tl c4089tr
noncomputable def c4089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4089t⟩
theorem c4089tl_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tl.values = true := by
  decide +kernel
theorem c4089tr_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tr.values = true := by
  decide +kernel
theorem c4089t_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4089tl c4089tr (by decide +kernel) c4089tl_closed c4089tr_closed
noncomputable def c4089 : VerifiedNonhalting4 := ⟨c4089M,
  GhostNGram.check_neverHalts c4089M c4089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4089t_closed)⟩
noncomputable def c4090M : Machine 4 := unpackMachine4 21807780477
noncomputable def c4090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c3100c3c3030300f1
noncomputable def c4090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33ffcf2fff703233c83fe
noncomputable def c4090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4090tl c4090tr
noncomputable def c4090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4090t⟩
theorem c4090tl_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090tl.values = true := by
  decide +kernel
theorem c4090tr_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090tr.values = true := by
  decide +kernel
theorem c4090t_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4090tl c4090tr (by decide +kernel) c4090tl_closed c4090tr_closed
noncomputable def c4090 : VerifiedNonhalting4 := ⟨c4090M,
  GhostNGram.check_neverHalts c4090M c4090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4090t_closed)⟩
noncomputable def c4091M : Machine 4 := unpackMachine4 21807812477
noncomputable def c4091tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff4c3fd003c40ff1303f4300c0cf300ff0000c033f00ffc03fcc
noncomputable def c4091tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfff3fffcc0fc30ffcc3fc03fe30ff830f233ff4c032303f8cffe
noncomputable def c4091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4091tl c4091tr
noncomputable def c4091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4091t⟩
theorem c4091tl_closed : every (GhostNGram.checkLocal c4091M c4091S 2) c4091tl.values = true := by
  decide +kernel
theorem c4091tr_closed : every (GhostNGram.checkLocal c4091M c4091S 2) c4091tr.values = true := by
  decide +kernel
theorem c4091t_closed : every (GhostNGram.checkLocal c4091M c4091S 2) c4091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4091tl c4091tr (by decide +kernel) c4091tl_closed c4091tr_closed
noncomputable def c4091 : VerifiedNonhalting4 := ⟨c4091M,
  GhostNGram.check_neverHalts c4091M c4091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4091t_closed)⟩
noncomputable def c4092M : Machine 4 := unpackMachine4 24751684477
noncomputable def c4092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3fecfc8ff20f0f0f2c0cb3323c300300cc0c0c03c4cf2
noncomputable def c4092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4092t⟩
theorem c4092t_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092t.values = true := by
  decide +kernel
noncomputable def c4092 : VerifiedNonhalting4 := ⟨c4092M,
  GhostNGram.check_neverHalts c4092M c4092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4092t_closed)⟩
noncomputable def c4093M : Machine 4 := unpackMachine4 25391684477
noncomputable def c4093tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffe30ff80ffe303f8c0320c3c803fe003c40fcc0ff30300c000c00ff00cf300ff1
noncomputable def c4093tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff03ffc33ffccffccfff00ffc30ffcc3ff303f03fcc3ff3303fcc3ff
noncomputable def c4093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c4093tl c4093tr
noncomputable def c4093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4093t⟩
theorem c4093tl_closed : every (GhostNGram.checkLocal c4093M c4093S 2) c4093tl.values = true := by
  decide +kernel
theorem c4093tr_closed : every (GhostNGram.checkLocal c4093M c4093S 2) c4093tr.values = true := by
  decide +kernel
theorem c4093t_closed : every (GhostNGram.checkLocal c4093M c4093S 2) c4093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c4093tl c4093tr (by decide +kernel) c4093tl_closed c4093tr_closed
noncomputable def c4093 : VerifiedNonhalting4 := ⟨c4093M,
  GhostNGram.check_neverHalts c4093M c4093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4093t_closed)⟩
noncomputable def c4094M : Machine 4 := unpackMachine4 118156477
noncomputable def c4094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030ccc3f303f000c00f033c0ff0
noncomputable def c4094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3fecffb03e0f3703233cb0fe
noncomputable def c4094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4094tl c4094tr
noncomputable def c4094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4094t⟩
theorem c4094tl_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094tl.values = true := by
  decide +kernel
theorem c4094tr_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094tr.values = true := by
  decide +kernel
theorem c4094t_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4094tl c4094tr (by decide +kernel) c4094tl_closed c4094tr_closed
noncomputable def c4094 : VerifiedNonhalting4 := ⟨c4094M,
  GhostNGram.check_neverHalts c4094M c4094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4094t_closed)⟩
noncomputable def c4095M : Machine 4 := unpackMachine4 182156477
noncomputable def c4095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c4095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3fecffb03e0f3703233cb0fe
noncomputable def c4095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4095tl c4095tr
noncomputable def c4095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4095t⟩
theorem c4095tl_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tl.values = true := by
  decide +kernel
theorem c4095tr_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tr.values = true := by
  decide +kernel
theorem c4095t_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4095tl c4095tr (by decide +kernel) c4095tl_closed c4095tr_closed
noncomputable def c4095 : VerifiedNonhalting4 := ⟨c4095M,
  GhostNGram.check_neverHalts c4095M c4095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4095t_closed)⟩
noncomputable def c4096M : Machine 4 := unpackMachine4 246156477
noncomputable def c4096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c3f83fecff83f2c0c80f233cb03e
noncomputable def c4096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4096tl c4096tr
noncomputable def c4096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4096t⟩
theorem c4096tl_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tl.values = true := by
  decide +kernel
theorem c4096tr_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tr.values = true := by
  decide +kernel
theorem c4096t_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4096tl c4096tr (by decide +kernel) c4096tl_closed c4096tr_closed
noncomputable def c4096 : VerifiedNonhalting4 := ⟨c4096M,
  GhostNGram.check_neverHalts c4096M c4096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4096t_closed)⟩
noncomputable def c4097M : Machine 4 := unpackMachine4 438156477
noncomputable def c4097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f34ccc3f300f13fc0c0c00c0cf00fc0f0c
noncomputable def c4097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0c0f33ec3f83fecfc8ff2cccb0f233cb03e
noncomputable def c4097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4097tl c4097tr
noncomputable def c4097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4097t⟩
theorem c4097tl_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tl.values = true := by
  decide +kernel
theorem c4097tr_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tr.values = true := by
  decide +kernel
theorem c4097t_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4097tl c4097tr (by decide +kernel) c4097tl_closed c4097tr_closed
noncomputable def c4097 : VerifiedNonhalting4 := ⟨c4097M,
  GhostNGram.check_neverHalts c4097M c4097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4097t_closed)⟩
noncomputable def c4098M : Machine 4 := unpackMachine4 502156477
noncomputable def c4098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4fcc3c30ccc00c43f03fc0f3000c0c3033c0c0c
noncomputable def c4098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0c0f0fec0fb33e0ff8cf2cfcb3320f37032c3c8ff2
noncomputable def c4098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4098tl c4098tr
noncomputable def c4098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4098t⟩
theorem c4098tl_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tl.values = true := by
  decide +kernel
theorem c4098tr_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tr.values = true := by
  decide +kernel
theorem c4098t_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4098tl c4098tr (by decide +kernel) c4098tl_closed c4098tr_closed
noncomputable def c4098 : VerifiedNonhalting4 := ⟨c4098M,
  GhostNGram.check_neverHalts c4098M c4098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4098t_closed)⟩
noncomputable def c4099M : Machine 4 := unpackMachine4 566156477
noncomputable def c4099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c83f13f300f10f34c0c3c303f000c0cf03fc0ccc
noncomputable def c4099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8303ccfb0fe0ffb3f23fc8cf203cb0f20fcb03e
noncomputable def c4099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4099tl c4099tr
noncomputable def c4099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4099t⟩
theorem c4099tl_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099tl.values = true := by
  decide +kernel
theorem c4099tr_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099tr.values = true := by
  decide +kernel
theorem c4099t_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4099tl c4099tr (by decide +kernel) c4099tl_closed c4099tr_closed
noncomputable def c4099 : VerifiedNonhalting4 := ⟨c4099M,
  GhostNGram.check_neverHalts c4099M c4099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4099t_closed)⟩
noncomputable def c4100M : Machine 4 := unpackMachine4 630156477
noncomputable def c4100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c4100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0f0fe0ffb3fe3fcb03ec3c8cf2cfcb33e
noncomputable def c4100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4100tl c4100tr
noncomputable def c4100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4100t⟩
theorem c4100tl_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100tl.values = true := by
  decide +kernel
theorem c4100tr_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100tr.values = true := by
  decide +kernel
theorem c4100t_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4100tl c4100tr (by decide +kernel) c4100tl_closed c4100tr_closed
noncomputable def c4100 : VerifiedNonhalting4 := ⟨c4100M,
  GhostNGram.check_neverHalts c4100M c4100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4100t_closed)⟩
noncomputable def c4101M : Machine 4 := unpackMachine4 758156477
noncomputable def c4101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c4101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3fecffb03e0f3703233cb0fe
noncomputable def c4101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4101tl c4101tr
noncomputable def c4101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4101t⟩
theorem c4101tl_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101tl.values = true := by
  decide +kernel
theorem c4101tr_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101tr.values = true := by
  decide +kernel
theorem c4101t_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4101tl c4101tr (by decide +kernel) c4101tl_closed c4101tr_closed
noncomputable def c4101 : VerifiedNonhalting4 := ⟨c4101M,
  GhostNGram.check_neverHalts c4101M c4101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4101t_closed)⟩
noncomputable def c4102M : Machine 4 := unpackMachine4 886156477
noncomputable def c4102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3fecffb03ec0c8cf23fcb0fe
noncomputable def c4102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4102tl c4102tr
noncomputable def c4102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4102t⟩
theorem c4102tl_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102tl.values = true := by
  decide +kernel
theorem c4102tr_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102tr.values = true := by
  decide +kernel
theorem c4102t_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4102tl c4102tr (by decide +kernel) c4102tl_closed c4102tr_closed
noncomputable def c4102 : VerifiedNonhalting4 := ⟨c4102M,
  GhostNGram.check_neverHalts c4102M c4102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4102t_closed)⟩
noncomputable def c4103M : Machine 4 := unpackMachine4 1078156477
noncomputable def c4103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43cd3330fcc03c4ff03030cf000c00f00fc0f0c
noncomputable def c4103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0ccf33ec3f83fecfc8ff2cccb0f233cb03e
noncomputable def c4103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4103tl c4103tr
noncomputable def c4103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4103t⟩
theorem c4103tl_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103tl.values = true := by
  decide +kernel
theorem c4103tr_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103tr.values = true := by
  decide +kernel
theorem c4103t_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4103tl c4103tr (by decide +kernel) c4103tl_closed c4103tr_closed
noncomputable def c4103 : VerifiedNonhalting4 := ⟨c4103M,
  GhostNGram.check_neverHalts c4103M c4103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4103t_closed)⟩
noncomputable def c4104M : Machine 4 := unpackMachine4 1142156477
noncomputable def c4104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f34ccc3f300f13fc0c0c00c0cf00fc0f0c
noncomputable def c4104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0ccf33ec3f83fecfc8ff2cccb0f233cb03e
noncomputable def c4104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4104tl c4104tr
noncomputable def c4104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4104t⟩
theorem c4104tl_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104tl.values = true := by
  decide +kernel
theorem c4104tr_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104tr.values = true := by
  decide +kernel
theorem c4104t_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4104tl c4104tr (by decide +kernel) c4104tl_closed c4104tr_closed
noncomputable def c4104 : VerifiedNonhalting4 := ⟨c4104M,
  GhostNGram.check_neverHalts c4104M c4104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4104t_closed)⟩
noncomputable def c4105M : Machine 4 := unpackMachine4 1206156477
noncomputable def c4105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c4105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8333ccfb0fe0ffb3f23fc8cf203cb0f20fcb03e
noncomputable def c4105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4105tl c4105tr
noncomputable def c4105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4105t⟩
theorem c4105tl_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105tl.values = true := by
  decide +kernel
theorem c4105tr_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105tr.values = true := by
  decide +kernel
theorem c4105t_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4105tl c4105tr (by decide +kernel) c4105tl_closed c4105tr_closed
noncomputable def c4105 : VerifiedNonhalting4 := ⟨c4105M,
  GhostNGram.check_neverHalts c4105M c4105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4105t_closed)⟩
noncomputable def c4106M : Machine 4 := unpackMachine4 1270156477
noncomputable def c4106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c4106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30ffb3fe0ccf03eccfb3f2c3c8cf23fcb0fe
noncomputable def c4106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4106tl c4106tr
noncomputable def c4106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4106t⟩
theorem c4106tl_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106tl.values = true := by
  decide +kernel
theorem c4106tr_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106tr.values = true := by
  decide +kernel
theorem c4106t_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4106tl c4106tr (by decide +kernel) c4106tl_closed c4106tr_closed
noncomputable def c4106 : VerifiedNonhalting4 := ⟨c4106M,
  GhostNGram.check_neverHalts c4106M c4106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4106t_closed)⟩
noncomputable def c4107M : Machine 4 := unpackMachine4 118236477
noncomputable def c4107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc03c40cc33303cc0fc0ff000c00f033c0c0c
noncomputable def c4107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0fe0ffb3fe00fb03e0ff703233c80fe
noncomputable def c4107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4107tl c4107tr
noncomputable def c4107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4107t⟩
theorem c4107tl_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107tl.values = true := by
  decide +kernel
theorem c4107tr_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107tr.values = true := by
  decide +kernel
theorem c4107t_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4107tl c4107tr (by decide +kernel) c4107tl_closed c4107tr_closed
noncomputable def c4107 : VerifiedNonhalting4 := ⟨c4107M,
  GhostNGram.check_neverHalts c4107M c4107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4107t_closed)⟩
noncomputable def c4108M : Machine 4 := unpackMachine4 182236477
noncomputable def c4108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fecffb03e0ff703233cb0fe
noncomputable def c4108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4108tl c4108tr
noncomputable def c4108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4108t⟩
theorem c4108tl_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108tl.values = true := by
  decide +kernel
theorem c4108tr_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108tr.values = true := by
  decide +kernel
theorem c4108t_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4108tl c4108tr (by decide +kernel) c4108tl_closed c4108tr_closed
noncomputable def c4108 : VerifiedNonhalting4 := ⟨c4108M,
  GhostNGram.check_neverHalts c4108M c4108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4108t_closed)⟩
noncomputable def c4109M : Machine 4 := unpackMachine4 246236477
noncomputable def c4109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fecff80fec0c8cf2c0fb0fe
noncomputable def c4109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4109tl c4109tr
noncomputable def c4109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4109t⟩
theorem c4109tl_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109tl.values = true := by
  decide +kernel
theorem c4109tr_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109tr.values = true := by
  decide +kernel
theorem c4109t_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4109tl c4109tr (by decide +kernel) c4109tl_closed c4109tr_closed
noncomputable def c4109 : VerifiedNonhalting4 := ⟨c4109M,
  GhostNGram.check_neverHalts c4109M c4109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4109t_closed)⟩
noncomputable def c4110M : Machine 4 := unpackMachine4 438236477
noncomputable def c4110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43fd3330fcc03c4ff03030cf000c03300fc0f0c
noncomputable def c4110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0f0f33ec3f83fecfc8ff2cccb0f233cb03e
noncomputable def c4110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4110tl c4110tr
noncomputable def c4110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4110t⟩
theorem c4110tl_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tl.values = true := by
  decide +kernel
theorem c4110tr_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tr.values = true := by
  decide +kernel
theorem c4110t_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4110tl c4110tr (by decide +kernel) c4110tl_closed c4110tr_closed
noncomputable def c4110 : VerifiedNonhalting4 := ⟨c4110M,
  GhostNGram.check_neverHalts c4110M c4110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4110t_closed)⟩
noncomputable def c4111M : Machine 4 := unpackMachine4 502236477
noncomputable def c4111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13330fcc0cc4ff000c0cf00fc0c0c
noncomputable def c4111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fecffb03e0ff703233cb0fe
noncomputable def c4111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4111tl c4111tr
noncomputable def c4111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4111t⟩
theorem c4111tl_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111tl.values = true := by
  decide +kernel
theorem c4111tr_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111tr.values = true := by
  decide +kernel
theorem c4111t_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4111tl c4111tr (by decide +kernel) c4111tl_closed c4111tr_closed
noncomputable def c4111 : VerifiedNonhalting4 := ⟨c4111M,
  GhostNGram.check_neverHalts c4111M c4111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4111t_closed)⟩
noncomputable def c4112M : Machine 4 := unpackMachine4 566236477
noncomputable def c4112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc83f13f300f10ff4c0c3c303f000c0cf03fc0ccc
noncomputable def c4112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83c3ccfb0fe0ffb3f23fc8cf203cb0f20fcb03e
noncomputable def c4112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4112tl c4112tr
noncomputable def c4112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4112t⟩
theorem c4112tl_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tl.values = true := by
  decide +kernel
theorem c4112tr_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tr.values = true := by
  decide +kernel
theorem c4112t_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4112tl c4112tr (by decide +kernel) c4112tl_closed c4112tr_closed
noncomputable def c4112 : VerifiedNonhalting4 := ⟨c4112M,
  GhostNGram.check_neverHalts c4112M c4112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4112t_closed)⟩
noncomputable def c4113M : Machine 4 := unpackMachine4 630236477
noncomputable def c4113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c4113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3c30ffb3fe000f03eccfb3f2c3c8cf23fcb0fe
noncomputable def c4113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4113tl c4113tr
noncomputable def c4113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4113t⟩
theorem c4113tl_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113tl.values = true := by
  decide +kernel
theorem c4113tr_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113tr.values = true := by
  decide +kernel
theorem c4113t_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4113tl c4113tr (by decide +kernel) c4113tl_closed c4113tr_closed
noncomputable def c4113 : VerifiedNonhalting4 := ⟨c4113M,
  GhostNGram.check_neverHalts c4113M c4113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4113t_closed)⟩
noncomputable def c4114M : Machine 4 := unpackMachine4 758236477
noncomputable def c4114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c4114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fecffb03e0ff703233cb0fe
noncomputable def c4114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4114tl c4114tr
noncomputable def c4114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4114t⟩
theorem c4114tl_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tl.values = true := by
  decide +kernel
theorem c4114tr_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tr.values = true := by
  decide +kernel
theorem c4114t_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4114tl c4114tr (by decide +kernel) c4114tl_closed c4114tr_closed
noncomputable def c4114 : VerifiedNonhalting4 := ⟨c4114M,
  GhostNGram.check_neverHalts c4114M c4114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4114t_closed)⟩
noncomputable def c4115M : Machine 4 := unpackMachine4 886236477
noncomputable def c4115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c4115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fecff8ffe03fb0fec0c8cf2c0f8cfe
noncomputable def c4115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4115tl c4115tr
noncomputable def c4115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4115t⟩
theorem c4115tl_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115tl.values = true := by
  decide +kernel
theorem c4115tr_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115tr.values = true := by
  decide +kernel
theorem c4115t_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4115tl c4115tr (by decide +kernel) c4115tl_closed c4115tr_closed
noncomputable def c4115 : VerifiedNonhalting4 := ⟨c4115M,
  GhostNGram.check_neverHalts c4115M c4115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4115t_closed)⟩
noncomputable def c4116M : Machine 4 := unpackMachine4 1078236477
noncomputable def c4116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c4116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fecffb03e0ff703233cb0fe
noncomputable def c4116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4116tl c4116tr
noncomputable def c4116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4116t⟩
theorem c4116tl_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116tl.values = true := by
  decide +kernel
theorem c4116tr_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116tr.values = true := by
  decide +kernel
theorem c4116t_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4116tl c4116tr (by decide +kernel) c4116tl_closed c4116tr_closed
noncomputable def c4116 : VerifiedNonhalting4 := ⟨c4116M,
  GhostNGram.check_neverHalts c4116M c4116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4116t_closed)⟩
noncomputable def c4117M : Machine 4 := unpackMachine4 1142236477
noncomputable def c4117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c4117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fecffb03e0ff703233cb0fe
noncomputable def c4117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4117tl c4117tr
noncomputable def c4117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4117t⟩
theorem c4117tl_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117tl.values = true := by
  decide +kernel
theorem c4117tr_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117tr.values = true := by
  decide +kernel
theorem c4117t_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4117tl c4117tr (by decide +kernel) c4117tl_closed c4117tr_closed
noncomputable def c4117 : VerifiedNonhalting4 := ⟨c4117M,
  GhostNGram.check_neverHalts c4117M c4117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4117t_closed)⟩
noncomputable def c4118M : Machine 4 := unpackMachine4 1206236477
noncomputable def c4118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fecffb03ec0c8cf20fcb0fe
noncomputable def c4118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4118tl c4118tr
noncomputable def c4118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4118t⟩
theorem c4118tl_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118tl.values = true := by
  decide +kernel
theorem c4118tr_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118tr.values = true := by
  decide +kernel
theorem c4118t_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4118tl c4118tr (by decide +kernel) c4118tl_closed c4118tr_closed
noncomputable def c4118 : VerifiedNonhalting4 := ⟨c4118M,
  GhostNGram.check_neverHalts c4118M c4118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4118t_closed)⟩
noncomputable def c4119M : Machine 4 := unpackMachine4 1270236477
noncomputable def c4119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c4119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fecffb03e0ff703233cb0fe
noncomputable def c4119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4119tl c4119tr
noncomputable def c4119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4119t⟩
theorem c4119tl_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tl.values = true := by
  decide +kernel
theorem c4119tr_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tr.values = true := by
  decide +kernel
theorem c4119t_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4119tl c4119tr (by decide +kernel) c4119tl_closed c4119tr_closed
noncomputable def c4119 : VerifiedNonhalting4 := ⟨c4119M,
  GhostNGram.check_neverHalts c4119M c4119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4119t_closed)⟩
noncomputable def c4120M : Machine 4 := unpackMachine4 2617316477
noncomputable def c4120tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c4f0f1000c4f3ccfcf3000f10cf30f0ccfc330300c000c03030fc03333cc
noncomputable def c4120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33700cd3ffc43ff1cffc7fff133fc40ff1c3fc4f3f10cfc733f1fcfc7cff1
noncomputable def c4120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c4120tll c4120tlr
noncomputable def c4120trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cbc03ecc3cbc0320c3c8f0f2fff373fcd3ff37cfcdc3f34cfcd0ff34c032
noncomputable def c4120trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3fc3cf00f3ff3fe0003f03cfccffbc3fe0cffb03fef03f803fe30ff8f3fe
noncomputable def c4120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c4120trl c4120trr
noncomputable def c4120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c4120tl c4120tr
noncomputable def c4120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4120t⟩
theorem c4120tll_closed : every (GhostNGram.checkLocal c4120M c4120S 2) c4120tll.values = true := by
  decide +kernel
theorem c4120tlr_closed : every (GhostNGram.checkLocal c4120M c4120S 2) c4120tlr.values = true := by
  decide +kernel
theorem c4120tl_closed : every (GhostNGram.checkLocal c4120M c4120S 2) c4120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c4120tll c4120tlr (by decide +kernel) c4120tll_closed c4120tlr_closed
theorem c4120trl_closed : every (GhostNGram.checkLocal c4120M c4120S 2) c4120trl.values = true := by
  decide +kernel
theorem c4120trr_closed : every (GhostNGram.checkLocal c4120M c4120S 2) c4120trr.values = true := by
  decide +kernel
theorem c4120tr_closed : every (GhostNGram.checkLocal c4120M c4120S 2) c4120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c4120trl c4120trr (by decide +kernel) c4120trl_closed c4120trr_closed
theorem c4120t_closed : every (GhostNGram.checkLocal c4120M c4120S 2) c4120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c4120tl c4120tr (by decide +kernel) c4120tl_closed c4120tr_closed
noncomputable def c4120 : VerifiedNonhalting4 := ⟨c4120M,
  GhostNGram.check_neverHalts c4120M c4120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4120t_closed)⟩
noncomputable def c4121M : Machine 4 := unpackMachine4 15417316477
noncomputable def c4121tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c4f0f1cc0c4f3ccfcf3000f10cf30f0ccfc330300c000c0f030fc03333cc
noncomputable def c4121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33730cd3ffc43ff1cffc7fff133fc40ff1c3fc4f3f10cfc733f1fcfc7cff1
noncomputable def c4121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c4121tll c4121tlr
noncomputable def c4121trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cbc03ecc3cbc0320c3c8f0f2fff373fcd3ff37cfcdc3f34cfcd0ff34c032
noncomputable def c4121trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ff00ffff3fe300ff03ffccffbc3fe0cffb03fef03f803fe30ff8f3fe
noncomputable def c4121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c4121trl c4121trr
noncomputable def c4121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c4121tl c4121tr
noncomputable def c4121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4121t⟩
theorem c4121tll_closed : every (GhostNGram.checkLocal c4121M c4121S 2) c4121tll.values = true := by
  decide +kernel
theorem c4121tlr_closed : every (GhostNGram.checkLocal c4121M c4121S 2) c4121tlr.values = true := by
  decide +kernel
theorem c4121tl_closed : every (GhostNGram.checkLocal c4121M c4121S 2) c4121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c4121tll c4121tlr (by decide +kernel) c4121tll_closed c4121tlr_closed
theorem c4121trl_closed : every (GhostNGram.checkLocal c4121M c4121S 2) c4121trl.values = true := by
  decide +kernel
theorem c4121trr_closed : every (GhostNGram.checkLocal c4121M c4121S 2) c4121trr.values = true := by
  decide +kernel
theorem c4121tr_closed : every (GhostNGram.checkLocal c4121M c4121S 2) c4121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c4121trl c4121trr (by decide +kernel) c4121trl_closed c4121trr_closed
theorem c4121t_closed : every (GhostNGram.checkLocal c4121M c4121S 2) c4121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c4121tl c4121tr (by decide +kernel) c4121tl_closed c4121tr_closed
noncomputable def c4121 : VerifiedNonhalting4 := ⟨c4121M,
  GhostNGram.check_neverHalts c4121M c4121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4121t_closed)⟩
noncomputable def c4122M : Machine 4 := unpackMachine4 1337356477
noncomputable def c4122tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbd91db1ab85ae476c6ae3ab91db1ab8076476c6ae00591db1ab800000000600002800040c002476c6ae0ab91db1ab8
noncomputable def c4122tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x77a76c51516be9db1454eafa76c515005e9db1454ef6476c6ae000280edc44003a76c5150abe9db1454
noncomputable def c4122tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1638829595320) c4122tllll c4122tlllr
noncomputable def c4122tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f5603b71b3ab58007c5c075603b71b16b58000c5c5f7a76c5153bde9db14542ad600031700558007c5c
noncomputable def c4122tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeafa76ed684abe9dbb5a15afa76ed68400e9dbb5a1ef5603b71b00000003281000076c4a0405e9dbb5a1
noncomputable def c4122tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1637859908716) c4122tllrl c4122tllrr
noncomputable def c4122tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 815672267860) c4122tlll c4122tllr
noncomputable def c4122tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d59db172d2ad676c5cb56b59db172dead676c5cb40029db172d2f7a76ed6857de9dbb5a1ef7a76ed6840559db172d
noncomputable def c4122tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x77a76c5cb56be9db172deafa76c5cb405e9db172d5f5676c5cb7bd59db172d003a76c5cb4abe9db172d
noncomputable def c4122tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 813256349485) c4122tlrll c4122tlrlr
noncomputable def c4122tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xead6d8d7b24ab5b635ec95ad6d8d7b24002b635ec95f7a76c5cb7bde9db172d0000d8d7b24055b635ec9
noncomputable def c4122tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeafad8d7b24abeb635ec95afad8d7b2400eb635ec92f56d8d7b257d5b635ec9ef56d8d7b2405eb635ec9
noncomputable def c4122tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 126087290569) c4122tlrrl c4122tlrrr
noncomputable def c4122tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 815672268589) c4122tlrl c4122tlrr
noncomputable def c4122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128477541793) c4122tll c4122tlr
noncomputable def c4122trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d580f75e15ad6005d787ab580175e1000a03dd78405580175e12f7ad8d7b257deb635ec9ef7ad8d7b24ab580175e1
noncomputable def c4122trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa001da88abc0000b9e5af00002e796bc00003825f5603dd787bd580f75e101500000e0800000ed896
noncomputable def c4122trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 813226227169) c4122trlll c4122trllr
noncomputable def c4122trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x170001eed97d580ed8aeef5603b62b81d580ed8ae2ad603b62b96b580ed8aeead603b62b8bd580ed8ae
noncomputable def c4122trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd8ba45d6b580076e2ead6001db8bbd400eddc6075003b7718bd400eddc65f5003b7718ab580076e2
noncomputable def c4122trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4036195548086) c4122trlrl c4122trlrr
noncomputable def c4122trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952204462) c4122trll c4122trlr
noncomputable def c4122trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeb62e92f2f56d8ba4bd7d5b62e92fef56d8ba4bfab5b62e92f0156d8ba4bcab5b62e92f5ad6d8ba4bc1d5b62e92f
noncomputable def c4122trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd8ba5dd7deb62e92fef7ad8ba4bc1deb62e92f2afad8ba4bd6beb62e92feafad8ba4bcbdeb62e92f
noncomputable def c4122trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25423964463) c4122trrll c4122trrlr
noncomputable def c4122trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef56d8ba5dcbd5b62e9775f56d8ba5dfab5b62e9770156d8ba5dcab5b62e9775ad6d8ba5dc1d5b62e977
noncomputable def c4122trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef7ad8ba5dcbdeb62e9775f7ad8ba5dfabeb62e977017ad8ba5dcabeb62e9775afad8ba5dc1deb62e977
noncomputable def c4122trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3949128055) c4122trrrl c4122trrrr
noncomputable def c4122trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727902583) c4122trrl c4122trrr
noncomputable def c4122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727902511) c4122trl c4122trr
noncomputable def c4122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128503209673) c4122tl c4122tr
noncomputable def c4122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6203b40038000), (unpackWindows 19 3 5 0x1def57de97bd077bd5f56be957d017a0077bd5afab2f560eafab5ad6b2ad602ac0028000), c4122t⟩
theorem c4122tllll_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tllll.values = true := by
  decide +kernel
theorem c4122tlllr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tlllr.values = true := by
  decide +kernel
theorem c4122tlll_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1638829595320) c4122tllll c4122tlllr (by decide +kernel) c4122tllll_closed c4122tlllr_closed
theorem c4122tllrl_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tllrl.values = true := by
  decide +kernel
theorem c4122tllrr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tllrr.values = true := by
  decide +kernel
theorem c4122tllr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1637859908716) c4122tllrl c4122tllrr (by decide +kernel) c4122tllrl_closed c4122tllrr_closed
theorem c4122tll_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 815672267860) c4122tlll c4122tllr (by decide +kernel) c4122tlll_closed c4122tllr_closed
theorem c4122tlrll_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tlrll.values = true := by
  decide +kernel
theorem c4122tlrlr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tlrlr.values = true := by
  decide +kernel
theorem c4122tlrl_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 813256349485) c4122tlrll c4122tlrlr (by decide +kernel) c4122tlrll_closed c4122tlrlr_closed
theorem c4122tlrrl_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tlrrl.values = true := by
  decide +kernel
theorem c4122tlrrr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tlrrr.values = true := by
  decide +kernel
theorem c4122tlrr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 126087290569) c4122tlrrl c4122tlrrr (by decide +kernel) c4122tlrrl_closed c4122tlrrr_closed
theorem c4122tlr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 815672268589) c4122tlrl c4122tlrr (by decide +kernel) c4122tlrl_closed c4122tlrr_closed
theorem c4122tl_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128477541793) c4122tll c4122tlr (by decide +kernel) c4122tll_closed c4122tlr_closed
theorem c4122trlll_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trlll.values = true := by
  decide +kernel
theorem c4122trllr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trllr.values = true := by
  decide +kernel
theorem c4122trll_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 813226227169) c4122trlll c4122trllr (by decide +kernel) c4122trlll_closed c4122trllr_closed
theorem c4122trlrl_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trlrl.values = true := by
  decide +kernel
theorem c4122trlrr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trlrr.values = true := by
  decide +kernel
theorem c4122trlr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4036195548086) c4122trlrl c4122trlrr (by decide +kernel) c4122trlrl_closed c4122trlrr_closed
theorem c4122trl_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952204462) c4122trll c4122trlr (by decide +kernel) c4122trll_closed c4122trlr_closed
theorem c4122trrll_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trrll.values = true := by
  decide +kernel
theorem c4122trrlr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trrlr.values = true := by
  decide +kernel
theorem c4122trrl_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25423964463) c4122trrll c4122trrlr (by decide +kernel) c4122trrll_closed c4122trrlr_closed
theorem c4122trrrl_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trrrl.values = true := by
  decide +kernel
theorem c4122trrrr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trrrr.values = true := by
  decide +kernel
theorem c4122trrr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3949128055) c4122trrrl c4122trrrr (by decide +kernel) c4122trrrl_closed c4122trrrr_closed
theorem c4122trr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727902583) c4122trrl c4122trrr (by decide +kernel) c4122trrl_closed c4122trrr_closed
theorem c4122tr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727902511) c4122trl c4122trr (by decide +kernel) c4122trl_closed c4122trr_closed
theorem c4122t_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128503209673) c4122tl c4122tr (by decide +kernel) c4122tl_closed c4122tr_closed
noncomputable def c4122 : VerifiedNonhalting4 := ⟨c4122M,
  GhostNGram.check_neverHalts c4122M c4122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4122t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
