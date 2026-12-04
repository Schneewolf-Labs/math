import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part187
noncomputable def c538M : Machine 4 := unpackMachine4 733439237
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf33c0cc0cf33000c000c030f0cc3c0c0cc
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf08c3fdf0ff403fdfcf3000f1c03c703fd
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c538tll c538tlr
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcfc333c0cccc333c0338c3c2f0f0800ce00ccc0ff3
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 3485287217
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03fc330338c330ccfcc20f080f100c3031330b00e
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 8605287237
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff13c300f133c73f000c3030c3c0c0c
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33ccf303383ce0cccff3
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 8605287337
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f033833333cc0f100c000c30303c2
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 8605287377
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00083c2003bc0c00c000c30300f1
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cc00f303fc33033803330cc333
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 8605287397
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccccf3003c3c200c0c0c03c40ce
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 8605287457
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffc3ccf33338333f03c0f10f0bc3100c0c3cfcc40ce
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 8605287537
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f10fc4f3c00c03f030f00fc
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cff30f3833333cfc0f
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 8605287577
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc3c200c0c3c03c40ce
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 8605287597
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f033c33333cfc0f03c43c200c033030f00ce
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 15005303217
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0bfc20f080c2c30b3c233370f1c03403100c3c3003c7ccd
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fff33ccccf3333ccc33f0cc033033b0cec0cc333
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 15005311217
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0ffc330338c330ccfccd0f080f100c3c30333700e
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 15005319217
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc23337ccd0f0b0f10337c3000c0c3003c70cd
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0fccf3f3cc03fccccf33033b0ce0ccff33
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 15005343217
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3e3294a4d5ad6d2529358b5b294a4d40f88003a256b5b294a4d5f16ca529356b5a000e8940004a5228100014948a05f14800018000000000601ad480001800000000ca062d68003a25
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f494a514007807494500003a4a4f5f1680749350001294a4f4007ca529456b5a01d24d5f168e9293503e23a4a4d5ad68e929357c5b494a4d40f8d2529358b5a3a4a4d62d68074935
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394127935797) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8b5b2949b2df16ca526cb001f494a2ac00780038ab001f294a2adad6ca526cb000001a9e6dad6800048f03e2000123c0034a5251600012914c080030003516000d49494580004a4a79b
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad680036d38b5a000db4e2d680746cb03e23a49b2dad680746cb7c5a01d1b2dad68e926cb8b5a3a49b2df16d2526cb6b5b4949b2e2d6d2526cb03e34949b2df168e926cb
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66784143051) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3a0e92a4a529480018000), (unpackWindows 6 3 5 0xf8800f7c5b16b5ad68000), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394127935797) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66784143051) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 15005351217
noncomputable def c552tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1977c34518197000025f45146065c000097c3451819700005df00346065c001977c00d1819700005df0d146065c000177c0003819700065df0000e065c005db340000003000000000000000c0176d53400000030000001f0000e065c000097c00d181970
noncomputable def c552tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xc5010176d500000380d496d53514514518025b54d0d1451460176d5343451451805db54d451451460176d53400034518025b54d003451460176d53400000d1800065df45146065c096d53400000d18025b54d0000d1460176d53400d145180
noncomputable def c552tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 413215667788144) c552tlll c552tllr
noncomputable def c552tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x5db551451460351976d545145180d465db543451460350096d50d145180d405db543451460350096d545145180d4025b5400d1460350176d500345180d405db540003460350005db00000380d4025b540003460351976d50000d180d465db5400d146035
noncomputable def c552tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x60000033858000001181981c2600019745181981f40000000003146020000000e0660180800065c34606607d00000945181981f400002434606607d00001700381981f400065c00e06607d0000170d181981f400005d14606607d
noncomputable def c552tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 235298941) c552tlrl c552tlrr
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 458722023544250421) c552tll c552tlr
noncomputable def c552trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x18381981c5e000000460660717801976d145181c5600025b451460715800176d145181c560000000e0660717800096c345181c560005db0d1460715800176c00d181c560065db0000e0715800096c00d181c560065db003460715801976c345181c56
noncomputable def c552trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x600380a5d2c00000000e071f5f00000081981c5c6c00065c000381b2b0000170000036cec65db54000000d0f0005db000000343c00001800e0652820001920000e0299800005c000381c6e00000081981c240c00000000033971b
noncomputable def c552trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1724456115294) c552trll c552trlr
noncomputable def c552trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x65c346071f6f00000945181c7dbc000024346071f6f00001700381c7dbc00065c00e071f6f0000170d181c7dbc05db54345180d670096d5451460359c05db5400d180d670176d50000e0359c025b5400d180d670096d50d1460359c05db55145180d67
noncomputable def c552trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x25b451819560c00176d1460655830005db003819560c00096c3460655830005db0d1819560c00005d181981b730065db000003560c00005c381981b7300019745181c7dbc000024381981b730000094606606dcc00096c00e065583
noncomputable def c552trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6396381175663) c552trrl c552trrr
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10613860624502119) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 412041986186326) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x4606600e06604514600d14600034600000e04518190d18190038194514510d14510034510000d1000003000000), (unpackWindows 11 4 6 0x65db0005db00025b0001970000171976d50176d50096d5000009000006000000), c552t⟩
theorem c552tlll_closed : every (GhostNGram.checkLocal c552M c552S 3) c552tlll.values = true := by
  decide +kernel
theorem c552tllr_closed : every (GhostNGram.checkLocal c552M c552S 3) c552tllr.values = true := by
  decide +kernel
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 3) c552tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 413215667788144) c552tlll c552tllr (by decide +kernel) c552tlll_closed c552tllr_closed
theorem c552tlrl_closed : every (GhostNGram.checkLocal c552M c552S 3) c552tlrl.values = true := by
  decide +kernel
theorem c552tlrr_closed : every (GhostNGram.checkLocal c552M c552S 3) c552tlrr.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 3) c552tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 235298941) c552tlrl c552tlrr (by decide +kernel) c552tlrl_closed c552tlrr_closed
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 3) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 458722023544250421) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trll_closed : every (GhostNGram.checkLocal c552M c552S 3) c552trll.values = true := by
  decide +kernel
theorem c552trlr_closed : every (GhostNGram.checkLocal c552M c552S 3) c552trlr.values = true := by
  decide +kernel
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 3) c552trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1724456115294) c552trll c552trlr (by decide +kernel) c552trll_closed c552trlr_closed
theorem c552trrl_closed : every (GhostNGram.checkLocal c552M c552S 3) c552trrl.values = true := by
  decide +kernel
theorem c552trrr_closed : every (GhostNGram.checkLocal c552M c552S 3) c552trrr.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 3) c552trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6396381175663) c552trrl c552trrr (by decide +kernel) c552trrl_closed c552trrr_closed
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 3) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10613860624502119) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 3) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 412041986186326) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 15005383217
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfdf3c3c3100c3c3033c00f1
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff3383330f080ce3338cf3
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 15005391217
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f033833333cfcfd0f080f100c3c3033f7c0e
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 15005399217
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0ce0ccccf333f7cfd00c3c3003c43c2
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 21405287237
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2c3c43c2cf0bccc00c300c33300f1
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf333033b0ce0cccf33
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 21405287337
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33333cfc3f03c43c200c030c33300ce
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 21405287377
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30ccc00c00f00333ccc
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f0efc3800e0c080c20f0830e
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c558tll c558tlr
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcc3fffcc03ff0ffcf3fccccf30ccc03330cfc333cccff3
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 21405287397
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3383f10f08fcc00c00f033300f1
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f0ccccf33fcc33f
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 21405287477
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e033bc0e0f08c0e3c38ffc03c40fc00c00f033f03f1
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fcf3ffcfcff300fc3330f3bfce33ccc3f
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 21405287537
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccf30f383333fcc3c203c43f10ff00300fc0cfc3ff00ce
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 21405287577
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc3c20338ffc00c0cfc03c43ce
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 21405287597
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffcff30ccccf3f0fc0ce0fc43c23ff00300fc0cfc03c43ce
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 35687237
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fec3f83fe3f083c2cf080fec3c4ccc03c700c00c30303030cf1
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 1315719257
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0fec3f8fc20f0b3c2c0fb0cdc3c40cdc0c403030c0c0c03c4cc2
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 2595719257
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0f103370cd00c703100c0c3030300f1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0f80fec3f8fc233083c2cf0803e
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 3875719257
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fec3f8fc233083c2cf0b03e
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 8995719257
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0f103370cd00c703100c0c3030300f1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0f80fec3f8fc233083c2cf0803e
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 10275719257
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40cdc33703100c0c3030300f1
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fec3f8fc233083c2cf0b03e
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 14115719257
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0fec3f8fc20f0b3c2c0fb0cdc3c40cdc0c403030c0c0c03c4cc2
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 15395719257
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c703100c0c303030c31
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fec3f8fc233083c2cf0b03e
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 16675719257
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40cdc33703100c0c3030300f1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0f80fec3fb3c23008cc20f08fc2
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 20515719257
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f003f80ffe00f08c0cd0c308c03e003c433cc300c4c0f0000c330300c03033f1
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 21795719257
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0fec3f8fc20f0b3c2c0fb0cdc3c40cdc0c403030c0c0c03c4cc2
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 23075719257
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c3c40cdc33703100c0c3030300f1
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0f80fec3f8fc233083c2cf0803e
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 99759257
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30303f0cfc00f000c303030c30f0
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc70f13f3303103c4cf1
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c576tll c576tlr
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0f3fec3f83fe300f03ecf08fc233080cdc3373cd0f080fe
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 163759257
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2c3c40cdc33703100c0c3030300f1
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c0fecf08fc2c0fb0fe
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 227759257
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080cdc3340c2c0c40f100c0c3030330f1
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0fe0c0f30300fb03e0f0b3c23f080fe
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 419759257
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c333000cc030c0c3cc0cf000c303030c0ff0
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc34cf1cfc700dccc40f100c70310cc70f1
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83c2cf08fc2030b0c2c3343cdcf34cc2
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303c3f83fe0cfb33e03fb3fe
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 483759257
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33700dcc340cdc3c73f130c733103c400d
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8fc200fb03e33083c2cf340c2c30b3c2
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303cff800303fb0fe0ffb003
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 547759257
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0cd0f373cdc03730d03c70f1cfc40cd
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3c23f0803e0308cc23008302cc083c2
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c3feccf80fec3fb3fe
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 803759257
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f333031f0c7c0c00c0c303030ccc
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cc2f3080cd33c7cf1c0370cd
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3f80fe3f0bfc2c0fb0fe
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc333ffbffe30cc333
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 867759257
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080cdc334cc2c0c40f100c0c3030330f1
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0f80fecf08fc2ff0b0fe
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 1059759257
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373f13fc400d03c70f13f33031ccc43f1
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f83c2cf08fc20f373cdcc340cdc334cc2
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333cff803303fb0fe0ffb033
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 1123759257
noncomputable def c585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc373f1c0370f1c0c733103c4cf1
noncomputable def c585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c585tll c585tlr
noncomputable def c585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb3c23f08cc2c3343cdcf343c2
noncomputable def c585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccf3fe03fb0fe0ff8c33
noncomputable def c585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c585trl c585trr
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c585t⟩
theorem c585tll_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tll.values = true := by
  decide +kernel
theorem c585tlr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tlr.values = true := by
  decide +kernel
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c585tll c585tlr (by decide +kernel) c585tll_closed c585tlr_closed
theorem c585trl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trl.values = true := by
  decide +kernel
theorem c585trr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trr.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c585trl c585trr (by decide +kernel) c585trl_closed c585trr_closed
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 1187759257
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c586tll c586tlr
noncomputable def c586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3f0803ec0f83c2030b0c2330b3c2
noncomputable def c586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccf3fe03fb0fe0ff8c33
noncomputable def c586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c586trl c586trr
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586trl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trl.values = true := by
  decide +kernel
theorem c586trr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trr.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c586trl c586trr (by decide +kernel) c586trl_closed c586trr_closed
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 2595799257
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0fec3f8fc20f0b3c2c0fb0fdc3c40fdc0c403030c0c0c03c4cc2
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 3875799257
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40fdc3f703100c0c3030300f1
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3f8fc233083c2cf0b03e
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 7715799257
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703103c70f1c030c0c00c0c300030031
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f03e03fb0fecf08fc2c308cc20f0803e
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 10275799257
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3f803e0f0b3c23f0b03e
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 14115799257
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd303303100c0c30f0c00f1
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0fec3f8c3f3f0bfc2f3083c2cf0b03e
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 15395799257
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33080f1c3c40fdf03303100c0c303033c31
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0fe33fbcfeff0b03e0f0b3c23f080fe
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 16675799257
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f4002c0c40f100c0c3030330f1
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff03e03fb0fecf08fc2330bcc20f0bfc2
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 21795799257
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0fec3f8fc20f0b3c2c0fb0fdc3c40fdc0c403030c0c0c03c4cc2
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 23075799257
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0fec3f8fc20f0b3c2c0fb0fdc3c40fdc0c403030c0c0c03c4cc2
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 99839257
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f40c200f40f1c3c40fd00c40ccc33000c00c0c303033031
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f0c3c3f80c30f0c03ec0fb3c233083c23f080fe
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 163839257
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2c3c40fdc3f703100c0c3030300f1
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fecf08fc2c0fb0fe
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 227839257
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2c3c40fdc3f703100c0c3030300f1
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fecf08fc2c0fb0fe
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 419839257
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30ff0303030cccc0f3000c0c300cc0cf0
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f1c3c4cf10fc73313330fccc0c40f1
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc233083c2cf083fdccf40fdc3f73fd
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c3feccf80fec3fb3fe
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 483839257
noncomputable def c600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f433dccf40fdc3c73f1ccc4f3103c703d
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8fc200fb03e33083c2cff40c2c30b3c2
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c600t⟩
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tll.values = true := by
  decide +kernel
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 547839257
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13330fccc0c4ff000c0c3033c0c0c
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc083fdc0f40fdc3f73fd
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c601tll c601tlr
noncomputable def c601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf803ec0fb3c2c308cc20f08fc2
noncomputable def c601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f3fe03fb0fe0ff8cc3
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trl.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trr.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 739839257
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd330b03d03c70f103f4cccf330c0c00c0c30f033031
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcf03e03f8fc20f0b3c2ff0b0fe
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 867839257
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3083c203f70fd330b03103c4c0c00c0c30f0330f1
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcfe0fcf3f303fb0fe3f0bfc2c0f8cfe
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 1059839257
noncomputable def c604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c33333f000c0c300fc0ff0
noncomputable def c604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f73f13fc70f13f3303103c43f1
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c604tll c604tlr
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3fec3f83fe33cf03ecf08fc2330b0fd0ff73fd0f080fe
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c604t⟩
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tll.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tlr.values = true := by
  decide +kernel
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 1123839257
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd3fc43f1cfc703d03c4fccc0c4c0c00c0c3033330f1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc3fecff83f303f8fc2c0f83c2cff4cc2cf0b0fe
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 1187839257
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f73fdc3c703d03f4fccc0c4c0c00c0c3033300f1
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3cff8cf30fcc0fec3f8fc20f0b3c2c0f83fe
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 35687277
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3f83c2cf08fc2c3c400200c0c0c03c7002
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 99687297
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cfc203fb0fec3c43c200c0c0c03c73c2
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 163695297
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334c0c00c0c300030031
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303fb0fe000cfc2c3083c2cf0803e
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 163703297
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c400d033403100c0c3030300f1
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8fc2c3083c2cf0803e
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 163711297
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033403100c0c3030300f1
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8fc2c3083c2cf0803e
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 163743297
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c4c0310cc333ff00c0303f0cccfc330f00cfc33030000c030300c3c03ff0
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033403cd0033700f1c003700cd0fcc70f3133cc43331c0cc4c33103cc400f1
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0b003e00f08ccc20f30b03c203308c0c20c30b0fcd30f340fcd33f370cc2
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0ccfc33000c0cfec33f8c0c3003fb0f3e33cf8c33e00cfb033e03cfb00fe
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 163751297
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc33430200c40f100c0c3030330f1
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3fb3c2030b0c20f08fc2
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 163759297
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080cdc3340c200c40f100c0c3030330f1
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00c303cc0c0fecf08fc200fb0fe
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 163775297
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8fc2c3083c2cf0803e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 163783297
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c4c3df03003100c0c303033c31
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00c0fec3f8cfe3f0bfc2c3083c2cf0803e
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 163791297
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd303003100c0c30f0c00f1
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec00cc3ef0f80fe3f0bfc2c3083c2cf0803e
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 163831297
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8fc2c3083c2cf0803e
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 163839297
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080fdc3f40c200c40f100c0c3030330f1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c00c3c3cf0c0fecf08fc200fb0fe
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 227687297
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec00f3c23f080fec3c400200c0c0c03c43c2
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 291687297
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00cfc203fb0fec3c43c200c0c0c03c73c2
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 419695297
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3c203f800330300f100c0c3000300cd
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 419703297
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb00303083c200f80f10034c0c00c0c3000c40cd
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 419711297
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030f0803e03f80f100c0c3030300cd
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 419735297
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30c0fe03343c2c00cc0c3c3033000c0c303cc00f1
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 419743297
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c030033103cc433f0000c030300c3c03ff0
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000c0f3e003f803c200f340fcd03308033e
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 419751297
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00c0c20f0803e03c40cd00c0c303030302
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 419759297
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30f0030f080fe0c0cf0c03c4f3000c0c3030300cd
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 419775297
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c3c203f80f100c0c3030300fd
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 419783297
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7c3103c4c0c00c0c30f0c3c0c
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3f83c203f4cfdf3f40fe
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 419791297
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec00cc3ef3f43c2f0f80f103f7c3000c0c303030cfd
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 419831297
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c3c203f80f100c0c3030300fd
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 419839297
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f0cc00300f0c00fe033f403c2033f80cf10fc3000f10fcc000300c0c00f300c03000fd
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 483687297
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30030f080fe30c403030300f1
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 547687297
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec00cfc20f0b3c203f8002c0080f100c0c0cc3c4c02
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1891687297
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c3c200c0c0c03c40fe
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 4451687297
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03fb003300c00200c0c0c03c43c2
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 5731687297
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000f003300c3c200c0c0c03c40fe
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 8291687297
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c3c200c0c0c03c40fe
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 10851687297
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03fb003300c00200c0c0c03c43c2
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 12131687297
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000f003300c3c200c0c0c03c40fe
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 15971687297
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03fb003300c0f100c0c0c30c43c2
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 17251687297
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300ff0fe3f080fec00c3c2c008c02c3c403030300f1000b3c2
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 18531687297
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c3c200c0c0c03c40fe
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 22371687297
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c3c200c0c0c03c40fe
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 24931687297
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0cc030c0cf03000c3c203f8f0c00c0c0c03c7003
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 739695297
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c3f80333f083c2cf080fe03340f1c3c400c00c0c3030330cd
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 739703297
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c400d033403100c0c3030300f1
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f8fc2c3083c2cf0803e
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 739711297
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb03300fb3c23f080fec3370f10334c0c00c0c3003c43c2
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 739735297
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3033f8c033303cc03c2303340ccd3333400fe
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 739743297
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303ccccfe300cc00fe3033403c2033fb3331ccc303331cc0300030cc0c0300c0cc3000f1
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 739751297
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203370cd0c080f100c0c3030330f1
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300f80fec3fb3c2030b0c20f08fc2
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 739775297
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec0ccfc20f0b3c203fb0f103f4c0c00c0c3003c70fd
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 739783297
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f7c0c00c0c303033c31
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f8cfef3fbfc20f0b3c23f080fe
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 739791297
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f4c0c00c0c30f0c00f1
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f0f80fec3fbfc20f0b3c23f08c3e
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 739831297
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec0ccfc20f0b3c203fb0f103f4c0c00c0c3003c70fd
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 803687297
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec0cf3c23f080fe03c70f100c0c0c30c43c2
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 867687297
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec0ccfc20f0b3c203f8002c0080f100c0c0cc3c4c02
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 931687297
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cf0feff080fec0cc3c2cf080f100c0c0cc3c4fc2
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 1059703297
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb0330f083cd030803e003403103c4cf000c0c3030300cd
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1059711297
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3c203f80f100c0cf030303cd
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1059735297
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccc03330fcc00fe03f3403c2033f80cf10fc3000f10ffc0003003cc030f00c03003cd
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 1059743297
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f8c03300f080fcd033080f3e003c4300c03cc433f0000c030f00ffc003cd
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1059751297
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03303c0803c2003f800f1000c030f00c03003cd
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 1059783297
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4c0c00c0cf0f3c3c0c
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f83c20ff4ffdfff40fe
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 1059791297
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb03303fbffd0f08cfe0ff7c0c03c7cf000c0cf03030ffd
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 2403687297
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fcffb033c3f8fc203f83fe0f0b0f133c4ccc00c0c0c03c73c2
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 4963687297
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f3fec0cf0fe3f080fe0ff83c233c400203c40303030cccc3c73c2
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 6243687297
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c033c0cc3fe03fb0fecffb3c233c43c203c40303030cccc3c4fc2
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 10083687297
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03c3c203f83fe30c40f100c0c0c3330cf1
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 11363687297
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233c4002c0080f100c0c0c33330f1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f3fec0cf0fecf08fc203f83fe
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 16483687297
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff3fec0cf0fe3f080fe0ff83c2c3c4cf130c40303030ccc03c73c2
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 17763687297
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233c4002c0080f100c0c0c33330f1
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff3fec0cf0fecf08fc203f83fe
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 22883687297
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0fe0ffb03303c4cf100c0c0c33303c2
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 1187695297
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080cdc3340c230300f100c0c3000330f1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303fb0fe00cc03e0f0b3c23f0b03e
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 1187703297
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30800d03370cd00c40f100c0c3030330f1
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c0f80fec3f8fc233083c2cf0803e
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 1187711297
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3f803ecf08fc2c0f8cc203370cd03c403030c0c0cc3c43c2
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 1187735297
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd0333400f10cc33330c033c733300c0300330000c330300ccc3300c
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3333ccccfe303f80cfe300cf33c2300f803c20c30b30c20cf0800fe
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 1187743297
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd0c3083331cccc400f1cc030330c000c330300c033330c
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cc0cfe333f8c033300f800fe00f0833c2ccf08c0fe
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 1187751297
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0cd0c0b30203c70f100c0c3030300cd
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf03e03fb0fecf08fc2c308cc20f0803e
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 1187759297
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c200f0800f13033430c2cc030330c000c330300c033330c
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ccc0330cccf3333303f80cfeccf08c03e003f8ccfe
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 1187775297
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303fb0fe3f083c2cf0b03ec3f70f103f4c0c00c0c3003c4cc2
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 1187783297
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd330b0f130f40fdf033c3100c0c3030300f1
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf0fe33fbcfeff0b03e0f0b3c23f080fe
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 1187791297
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd33080fdc3f4cfd30300f100c0c30f0c30f1
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc3e03fb0feff0b03e0f0b3c23f08c3e
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 1187831297
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303fb0fe3f083c2cf0b03ec3f70f103f4c0c00c0c3003c4cc2
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 2531687297
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f03333cc00f03c43c200c0c0c03300fe
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 5091687297
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc3c200c0c0c03c40fe
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part187
