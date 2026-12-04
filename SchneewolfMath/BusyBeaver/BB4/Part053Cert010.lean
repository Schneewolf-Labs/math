import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c725M : Machine 4 := unpackMachine4 3584757367
noncomputable def c725tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x573696bede0aae35ed954cab8d7b65539be35ed954000a0026ca0000012d944000000004037c28009b18000096bec639be012d944
noncomputable def c725tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x136895e6f80000a0400000022810000d7d8a055cdbdafb780154f6bede0b953dafb78ce54f6bede37cdbdafb78
noncomputable def c725tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3834774223736) c725tlll c725tllr
noncomputable def c725tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32ae25afdb5cab800276d79be0009db52ab896bf6d739cb5f6ca9000ad7db2a405cb5f6ca92e72d7db2a4aae0009db5
noncomputable def c725tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050ae6f8d7dabb77c28000302000096c8c08aae35f6aed2ab8f6bf6d72ae3dafdb5e6f8f6bf6d72ae35f6aed
noncomputable def c725tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3968052428213) c725tlrl c725tlrr
noncomputable def c725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3968014182549) c725tll c725tlr
noncomputable def c725trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37cda5b2f722e72f6bd56b39cbdaf55a573696cbdc8002bdaf55a017296bd568b9ca5af55ace7296bd56805cbdaf55a
noncomputable def c725trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55012de3f0154000120d5cd8000e27df36000389f7cdbdb2f722e54f6cbdcb3953db2f725736f6cbdcb8530000483
noncomputable def c725trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22881709938) c725trll c725trlr
noncomputable def c725trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3012d7cbce54d7b78fd5cdb5ede3fdf36d7b78fc05535ede3fce5404b78fd5cd812de3fdf3604b78fcb9535ede3f
noncomputable def c725trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37cabdaf6db572a96bdb6f7caa5af6db572af6bdb6c00880096db2abcd7b5f2f2af35ed7cbe6fcd7b5f2f7c880096db
noncomputable def c725trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3968282580939) c725trrl c725trrr
noncomputable def c725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795912363583) c725trl c725trr
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710604122) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ed7a5af6bda04b40048000), (unpackWindows 14 3 5 0x39be655c2ab9be6d5cde7392e7202e7395172a0155be140028000), c725t⟩
theorem c725tlll_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlll.values = true := by
  decide +kernel
theorem c725tllr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tllr.values = true := by
  decide +kernel
theorem c725tll_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3834774223736) c725tlll c725tllr (by decide +kernel) c725tlll_closed c725tllr_closed
theorem c725tlrl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlrl.values = true := by
  decide +kernel
theorem c725tlrr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlrr.values = true := by
  decide +kernel
theorem c725tlr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3968052428213) c725tlrl c725tlrr (by decide +kernel) c725tlrl_closed c725tlrr_closed
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3968014182549) c725tll c725tlr (by decide +kernel) c725tll_closed c725tlr_closed
theorem c725trll_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trll.values = true := by
  decide +kernel
theorem c725trlr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trlr.values = true := by
  decide +kernel
theorem c725trl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22881709938) c725trll c725trlr (by decide +kernel) c725trll_closed c725trlr_closed
theorem c725trrl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trrl.values = true := by
  decide +kernel
theorem c725trrr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trrr.values = true := by
  decide +kernel
theorem c725trr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3968282580939) c725trrl c725trrr (by decide +kernel) c725trrl_closed c725trrr_closed
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795912363583) c725trl c725trr (by decide +kernel) c725trl_closed c725trr_closed
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710604122) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 6144757367
noncomputable def c726tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56300027583b750009d60c7540027580000012d9440000000040000025afa18000a00268a2f750009d60
noncomputable def c726tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x96c8c0958e813aba92ab004ebb87b7b813aba90000d7d0a040000134895bdee04eaea71db813aba9
noncomputable def c726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c726tll c726tlr
noncomputable def c726trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeab0000120c0550000483bab0000120f1db800956a000a96bd54af7b800956aedee00255a958e800956a
noncomputable def c726trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x220025b4c055012dc3f000c04b5f2d58c0000c27bdd4000309fb750000c27c754000309caac0009c37
noncomputable def c726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404835325059) c726trl c726trr
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089930) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4b5e04b40048000), (unpackWindows 12 3 5 0x563aac60aac63b7edef7bdf1d576eabdd402a80028000), c726t⟩
theorem c726tll_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tll.values = true := by
  decide +kernel
theorem c726tlr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tlr.values = true := by
  decide +kernel
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c726tll c726tlr (by decide +kernel) c726tll_closed c726tlr_closed
theorem c726trl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726trl.values = true := by
  decide +kernel
theorem c726trr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726trr.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404835325059) c726trl c726trr (by decide +kernel) c726trl_closed c726trr_closed
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089930) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 8704757367
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf02300830200f40310cc433d03303c03f00f000000c0033003cc
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf3fcc3f3cfcf00fc3ccf3303ccc333f0b033cccccf3
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 11264757367
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3023c083310cf4c023f003cc0000cc00f00031
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f33fcf00fc3cccf33f0b03303cc3f3
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 12544757367
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3308fc20c0833d3008f0200c40cc0f303c00000cc03f00331
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00fcfccff3cc3f0f333ccf3330cf33303cc3f3
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 21504757367
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083310cf4c023f003cc0000cc00f00031
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fcf03fc3fccf33f0b03303cc3f3
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 24064757367
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3020cc433d30083cc0000cc00f00031
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fcf03fc3fccf33f0b03303cc3f3
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 25344757367
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3020cc433d30083cc0000cc00f00031
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fcf03fc3fccf33f0b03303cc3f3
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 11264757387
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233083310cf4c023f003cc00000c03300031
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cff3c03f30fc3cccf3c0cc333cccf3f3
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 24064757387
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233083310cf4c023f003cc00000c03300031
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcff3c0ff33fc3cccf3c0cc333cccf3f3
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 1024757427
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf303c3c0003c003300cfc
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf33cf7f3d30f7c3d0cf4c02
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 2304757447
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7ffc00c4c31f3003fc00030003300ffc
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f03333cfcf3f3f4c023cf7f3d33f7c02
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 3584757447
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7ffc00c70310ff33fc0000cc0f300ffc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cccf3f3cfcfd3cf7f3d33f4c02
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 4864757447
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4f31fcc433100c7031ccc4ffc0ff33fc330000003030c0f303ffc
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3cf00fc0cfcc200cccf33008002c008cfd3cf7f3df3f4cc2
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 8704757447
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4ffcfff003130f3c3c0000cc0f3003fc
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f03333cfcf3f3f4c023cf7f3d33f7c02
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 15104757447
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130f43fc3ff3ffcf300cfc0003c003303cfc
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0ff033f0cccf333f7cfd0cf4f3dfcf4c02
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 16384757447
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dfff0031f0c43fc0000cc0f300ffc
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc0cccf3f3ccc02fcf4cfdf3f7c02
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 17664757447
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dfff00310cf43fc0000cc0f300ffc
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cfc0233f7cfd300b033
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 22784757447
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc02c0cccf300c433d0000cc00ff0cfd
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 1027957467
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303333ccc020cf733d333b3fc00c703c0000cc00ff3031
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 1031157467
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c73fc00c70fc0000cc003f03fc
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf03330ccc0e0cf733d3008cce
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 1047157467
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33008ccec0cc0310000cc00ff033d
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 1059957467
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3ff3ffc00c7c3c0000cc0f3003fc
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cccfefcf4c02f00bcfe
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 1063157467
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c31f0f4ffcfff003133f3cfc0000cc0f3003fc
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfcfec0cfc33f00bc3e3cf7f3d3008cfe
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 1066357467
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dfff00310cf43fc0000cc0f300ffc
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cccfe300bc02f0fbcfe
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 1075957467
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33008cfec0cc0310000cc00ff033d
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 3584757487
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c73fc00c70fc0000cc003f03fc
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf3303f0330cf733d3008c33
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 16384757487
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c31f0f4ffcfff003133f3cfc0000cc0f3003fc
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3cfc3ff00b0333cf7f3d300bc33
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 22784757487
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc02c0cccf300c433d0000cc00ff03fd
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 3584757527
noncomputable def c754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff3fc003f30fc0f033c00000cc0f300fc0
noncomputable def c754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf7f3100f703d0cc7331fff0031c0c4f31
noncomputable def c754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c754tll c754tlr
noncomputable def c754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc2c0cccc2f308fc20ff73fdfcf40fdc3f4c02
noncomputable def c754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf333f3cfffcf00f33cfcf33fccc0f
noncomputable def c754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c754trl c754trr
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754tll_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tll.values = true := by
  decide +kernel
theorem c754tlr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tlr.values = true := by
  decide +kernel
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c754tll c754tlr (by decide +kernel) c754tll_closed c754tlr_closed
theorem c754trl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trl.values = true := by
  decide +kernel
theorem c754trr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trr.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c754trl c754trr (by decide +kernel) c754trl_closed c754trr_closed
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 16384757527
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0ffc33f3cfc0ff33c03f03cc00000cc00f03fc0
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf4f31fcc4c3df0c433100c703130c7331
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc2f008cc2f308ffdfff4cfd3cf7f3df3f4c02
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffffc3fc3ffcff3fcfff3f0cccf3f3cf03f
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 1043957547
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d300803103c43f100f033c0000cc03f003fc
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0f333cf3f33f3b0333038f0e333b333
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 1047157547
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33338fcec0cc3f10cf43fc0000cc000c4c02
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 1075957547
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff333f8ffec0cc3f10cf43fc0000cc000c4c02
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 2304757567
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033ccf30f0b0333fccc0200c433d03f0000330003c0ff00c2
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 3584757567
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd0cf403dc0f733d00c43fccff00fc0000cc0c3f3031
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf33cf03330cf3c230083c23f08ff3
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 6144757567
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d0c008f33100cc43331fccc430c000ff0c0c00000000c0f03000031
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c03cf0003cc00ff003f0033300cc0fc23c30bf0c2000cc30f3
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 8704757567
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0200c433d3008fc0000030033003fc
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033ccf3c0cf333c3cf3f3
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 11264757567
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc20f083020cf4c023c083fc00c43c00000cc03f00331
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33c3f3cfcf0f3c0cc0f333ccff3
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 12544757567
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf08fc23c0833d3008cc200c40fc0ff0cc000000c03f00331
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f00fcc3f0cfcfcf0f333cf33330cc3333cccff3
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 21504757567
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33083310cf4c023f003fc0000cc00f00031
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff33f0b03333cf03f
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 24064757567
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ffc0cccf33fcc33d30083fc0000cc000c43c2
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 25344757567
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0833d3008cc20ff00310000cc00f00331
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff3c0cccf30fcf03f
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 3584757587
noncomputable def c768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0ffc03f30fc0ff33c03f03cc00000cc00f03fc0
noncomputable def c768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3dc0f433dccf4f31fcc433100c7031ccc403d
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c768tll c768tlr
noncomputable def c768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3ff0b03330cccc2f30b3fdc3f43fd3008fc2
noncomputable def c768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccf0f3f3cfc03cc0fcfccff3ffcf0cf
noncomputable def c768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c768trl c768trr
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c768t⟩
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tll.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tlr.values = true := by
  decide +kernel
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768trl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768trl.values = true := by
  decide +kernel
theorem c768trr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768trr.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c768trl c768trr (by decide +kernel) c768trl_closed c768trr_closed
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 11264757587
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c083310cf4c023f003fc0000cc00f00031
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cff3c03f0cf33cc3f33f0b033c3cf3f3
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 16384757587
noncomputable def c770tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff03fc33f3cfccff33c03f03cc00000cc00f03fc0
noncomputable def c770tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf4f3d30f7c3d0cf73313cc7c31c0c4c310cc7f31
noncomputable def c770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c770tll c770tlr
noncomputable def c770trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cffc2f308fc2c0ccc02f008ffd33f7cfdfff4cc2
noncomputable def c770trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfff03ff0fcff30fcf3f3ffcf0ff
noncomputable def c770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c770trl c770trr
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c770t⟩
theorem c770tll_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tll.values = true := by
  decide +kernel
theorem c770tlr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tlr.values = true := by
  decide +kernel
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c770tll c770tlr (by decide +kernel) c770tll_closed c770tlr_closed
theorem c770trl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770trl.values = true := by
  decide +kernel
theorem c770trr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770trr.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c770trl c770trr (by decide +kernel) c770trl_closed c770trr_closed
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 24064757587
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30083310cf43fc0000cc00f00031
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3f33f0b03333ccff3
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 2304773207
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c403310f3033cc0000c730c00330300c00000300000c3030cc0
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f30c3c3cc2cf308c033cc00830c200cf4c33d0c00b30c2
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 3591173207
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x51e228192f40000a04000000228164969a3f1a2f763f0fe485c169a3f1a20bd00002810158fc3f921705bf0fc406496fc3f1017a28009a1800000000400000268f100000a00268c0b763f0fe48
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2def87f2ec6f7be1fcbb1000b87f2ec4ac961f87adbb2587e1eb405be1fcbb182e187e1eb4ac951f87adbb2547e1eb60b851f87ad82f404d1e564bd013479592e147e1eb64b861f87ad
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1263509) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x64960003499705813483e000a9a3d8297a28000302000a00018297058000d2692e0fc3d786ec9268f5e182e0fc3d7860b8268f5e192e00025744ac900095d192e09a3d786ec93f0f5e1
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2dd987e24fef7661f893f2dd947e24fc0560000483015804d24fef7651f893fbdeefc3d9c805bbf0f6722deefc3d9c9705e1f883e5c1747e20f9925d1f883e649787e20fb4530000483
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728054511678) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248415417809) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x187e28fc01347e1e9a3c0048000), (unpackWindows 17 3 5 0x497a82f57bdcb7b80b7bb24564a4b84170bdd85bb0056324b5c16bd140028000), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1263509) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728054511678) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248415417809) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 3594373207
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b200025726ac800095c9bb3404c9e5400049e2281000004c9e560bbc9fcab1bb340000a0400280099305dd8993f9a19a2800991800000000400000264f10082f000264600000002281
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56013283fbd5804ca0fc0560000483d14c000120d78300004835dd8000349d9058000c2682ee0025928002800060a668a0000c0a0bc0000302000a993d82977aa64f672
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719464569825) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x264993c0048000), (unpackWindows 13 3 5 0x5d9a82f105dd77ad5902b20bbb2f5600ac6416cd140028000), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719464569825) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 3597573207
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb46e26a4059d1b89a92a9c03d1a9400041a2281000003c1a566a700f46a55392001e960b351e8dc389cd47a370e00028007828000000004000001e0d10001547a370e00000002281
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cd403d1cde73500f4737726c0000e0e7399e8d56201540000e0c05500f073701667a355880029e0d50a53920002c7a6a700074d19ce746e26a4aa700074c1000a0001428b399e8d562
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771434973609) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7a00f03d1a78340038000), (unpackWindows 11 3 5 0x139ccb3980b39a9c553a735166a0154a7240028000), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771434973609) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 3607173207
noncomputable def c776tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b56030fd4000000008a06b56264fd4001580c3f500b56030fd40000a00264c0056264fd4000000000400000264f100642e0026460b56264fd40
noncomputable def c776tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d6b87eaac6b5ac9faab1000b87eaac405ae1faab1000b27eaac405ac9faab1000004c9e54ac800187adab200061eb4b5ac9faab1
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77472385) c776tll c776tlr
noncomputable def c776trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5aa64f66a2d6a993d9a8002800060a000a993d8299058000c26ab2004c9f76ac80000be12b200025726ac800095c92b2004c9f7590b8000302
noncomputable def c776trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad5800620fcb56013283fad5804ca0fcb56001883f85cc000120c0560000483016a0c3d9a8b5a830f66aad6a0c3d9a8056013283f
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979271079530) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979333647025) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xc0132061e993c0048000), (unpackWindows 11 3 5 0xc85eb5a96b5016b5640ac856ac2d5802b00028000), c776t⟩
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tll.values = true := by
  decide +kernel
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tlr.values = true := by
  decide +kernel
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77472385) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trl.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trr.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979271079530) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979333647025) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 3610373207
noncomputable def c777tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x85010000143c21404014c01c6d48815730071b522175cc01c6d48800014000950c055cc2543e078000000000080000002543c20031e640009506175cc2543e078
noncomputable def c777tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5cc7802543d9575d750f8173114c4800092d45731200024b515d75dc6d45cc4015750f8173100015c6d45cc4015771b517311575dc6d45cc455d750f81731
noncomputable def c777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 9768725) c777tll c777tlr
noncomputable def c777trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x15701c6cc521575c071b3148014c01c4224a157300710892975cc01c4224a3122c0000709853120007102e31e6400001808000500000c0a00014950f302973120007102e
noncomputable def c777trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5d730001c79bc532200071b435cc88001c6d0c55cc00071e6f005300000240c014c0095123f1575c950f320975d72543cc82799180000240d75cc0095123f
noncomputable def c777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411041284934738) c777trl c777trr
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408047662930289) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x70071b00950950f000240000), (unpackWindows 12 3 6 0x5cc78c7995d75c55d70055d731214c4975cc15730014c000140000), c777t⟩
theorem c777tll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tll.values = true := by
  decide +kernel
theorem c777tlr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlr.values = true := by
  decide +kernel
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 9768725) c777tll c777tlr (by decide +kernel) c777tll_closed c777tlr_closed
theorem c777trl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trl.values = true := by
  decide +kernel
theorem c777trr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trr.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411041284934738) c777trl c777trr (by decide +kernel) c777trl_closed c777trr_closed
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408047662930289) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 3613573207
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xac900095d1eb24002574405651faec900014788a040000134795675947ebb24ac9268fd40eb249a3f50250b8009a1800000000400000268f100000a00268c00000002281
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56013493f675804d24fcac9001882f85cc000120c0560000483eb2400620bd9258000c262b3a9a3d9a8002800060a64a00002f8650b8000302000a9a3d82bacea68f66a
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728725600221) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2689a3c0048000), (unpackWindows 10 3 5 0x3ace959d942fd648ac93250675802b00028000), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728725600221) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 3639173207
noncomputable def c779tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b560017d40ab200000a06b56032fd4001580cbf500b56032fd402d58005f500056264fd402d58993f501902800991800000000400000264f100000a00264c2b56264fd40
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ae5faab12d6b97eaac6b5ac9faab1016b27eaac4b5ac9faab1000b97eaac4ac800197adab200065eb4ac8013279500012788a040000132795ab2004c9e54002c9faab1
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c779tll c779tlr
noncomputable def c779trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb5aa64f66aad6a993d9a99058000ca6000a0001828002a64f60a016a993d9aaac800095c9ab200002f96b5a82faab1016a0beaac4b5a82faab12b2000257259028000302
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad5800660feb56000085f2d5804ca0feb56013283f2d5800660fe05300004830158000120cb5a801766a2d6a0cbd9aab5a832f66aad6a005d9a8056013283f
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24296748650) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979337841329) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x6400b8132065e993c0048000), (unpackWindows 11 3 5 0x15ad4b5a80b5ab205642b5616ac0158c8140028000), c779t⟩
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tll.values = true := by
  decide +kernel
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trl.values = true := by
  decide +kernel
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24296748650) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979337841329) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 3642373207
noncomputable def c780tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x85010000143c21405732000065e685d730950f7920532000065e685cc4800001404014c2543de4815730950f7920c48500025418000000000080000002543c20000014000950c0c5cc2543de48
noncomputable def c780tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc81a0000197500530065e5e04531200024b513175d43de5cc575d750f797315cc4800092d44531750f797315cc5d43de5cc4000550f7973114c4802543c55731200950f150055d43de5cc455d750f79731
noncomputable def c780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 9768725) c780tll c780tlr
noncomputable def c780trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x175cc01d4604a0055c950f31e855cc01d4604a5cc48001d44b8014c01d4604a317300751812800052543cc0a3122c00007498c4850000060231730065e5e0575cc01979781000140000302853120007512e
noncomputable def c780trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5cc80001d691cc5cc0000126715730025448fd75cc0095123f14c80001d691d214600000903005300000240c531700064c7a3175c950f31e975d72543cc7a5cc5c001931e8014c0095123f
noncomputable def c780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94382531529850) c780trl c780trr
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94334688401281) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x74001900950950f000240000), (unpackWindows 17 3 6 0x1732014c8175d73175c55d75cc5c53170055d731214c4975cc3173055cc00530c485000140000), c780t⟩
theorem c780tll_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tll.values = true := by
  decide +kernel
theorem c780tlr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tlr.values = true := by
  decide +kernel
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 9768725) c780tll c780tlr (by decide +kernel) c780tll_closed c780tlr_closed
theorem c780trl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780trl.values = true := by
  decide +kernel
theorem c780trr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780trr.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94382531529850) c780trl c780trr (by decide +kernel) c780trl_closed c780trr_closed
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94334688401281) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 3645573207
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfb240000a040000002281fdd89a3f920b76268fe48bdd89a3f9219f6268fe48fb240067900ac90019e40bb2400679019228009a1800000000400000268f100000a00268c0056268fe48
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfb3f47f2ec4056033cfc92b3f47f2ec7f7bd1fcbb167ef47f2ec6ecfd1fcbb12def47f2ec4002d1fcbb1016f47f2ec6ec90134795000004d1e54ac90134795fb2404d1e56f7bd1fcbb1
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85860993) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdee9a3d9cbf7ba68f672016e9a3d9c8002a68f60a64960003698b7ba68f672648a0000c0aec900095d164a000033b59f6033cfc9bdd80cf3f27f76033cfc92b240025744002800060a
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3f76013493f67d8000259cb76013493ffb24006e0bc056013493fbdd804d24fc05600004832b24006e0bfecf80196722b3e00659caecf8019672914c000120eec9001b82f
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1785538868850) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787593023433) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1902689a3c0048000), (unpackWindows 19 3 5 0x1f67eecf959f67effbdef7b96f7016ff64aec9159267d9fbb2f7616ec0158c9140028000), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85860993) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1785538868850) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787593023433) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 4864773207
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15550130ac972a40000c0800041a2281000004c1a554e50130ac9aaa40026060002800982800000000400000260d10072a400260600000002281
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15404c1cdc05500004835394000249d555000092772aa002550aaaa8009542000a0001428002a60d50a2a9c00255095230000483
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931583615746) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26098340048000), (unpackWindows 10 3 5 0x2aaab955aaa4e548aa72aaa539402a80028000), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931583615746) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 6144773207
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a073340007b504650001ed4268a0007b50015003aece0b340007b50000000004000001e0d100000a001e0827340007b50
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb3400f6cd1466603da68668c80f69a1000a75da68673980f69a1000003c1a5405980f69a12ce603da68733980f69a1
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68821633) c783tll c783tlr
noncomputable def c783trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1500000e0d199800745a9a32001d16805980eb45a2ce6001d16a739800745accd003db344002800040a000a783502b339800745a
noncomputable def c783trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8700075c39a28000287cb340007a2f015003c1cdf3340000a1fca280000e0d14a00003839cd0000287d1940000a1f
noncomputable def c783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648384209795) c783trl c783trr
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694019247313) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf03c1a03ac0038000), (unpackWindows 14 3 5 0x268ccd14466799ce739967301668ca33344e682cd002a00028000), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68821633) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783trl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783trl.values = true := by
  decide +kernel
theorem c783trr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783trr.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648384209795) c783trl c783trr (by decide +kernel) c783trl_closed c783trr_closed
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694019247313) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 8704773207
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d30080310cc403d0300cc00000c003c00fc0
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33308fc2c0cf3f3
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 9984773567
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0083f3d0c008033d0f0c403310ccf400313ff000cfc0330000000c300f0c03cf003031
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf33c3c00cf3003fc3f3f3fccc30ff03ccc033f00cc3cc23fc0830c200f0bccf3
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 2) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 11264773207
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020cc433d3008fc000000c03300031
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0f33f0b033cccf3f3
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 12544773367
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf023308c020cc433d0c08fc00330cc000000c00f00031
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3c0f3c3cf333c0ccc333ccc3f3
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 12544773567
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c23f08f020cf4c0233080fc00c4cc000000c03f00331
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33f0f3cfcf33330cc3333ccf00f
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 15104773207
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3310f3033cc0000c730c00000330000c3000cc0
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc033300fc30c200cf4c33d0c0083cc2
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 16410373207
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050a000a7935428aa880074c9000003c9a540003af26952aa3875d324002e1d795000000008a040005e4d100000000004000001e4d100000a001e4a000049a2281
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a030ebeb0168ec3afac05500f28b75452ec3b17805500003830154ebca2dc055030ed460154ec3b518aa8e1d872654520003078aa88018726000b876a8a9514830ec5e
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769971466) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1876000c61d775e403c9d87030ebc9a79340038000), (unpackWindows 4 3 5 0x2aa202a80028000), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 2) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769971466) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 17664773207
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33dcf300003100cc40cc00000030c0cc3003cc0
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33fcf308c033300ff30c20c00b30020c3083cc2
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 18944773367
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f020c008330200cf4003100cc40f3d30f303fc0303300cc00000030c00cf00cfcc
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cfccf3fcffcf33f333fccc03fcf3cf30f3333cf30330f308c033303ccc3f3
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
