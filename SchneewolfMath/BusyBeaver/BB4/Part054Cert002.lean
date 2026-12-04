import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part054
noncomputable def c388M : Machine 4 := unpackMachine4 164277547
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbc3df3c4c3d300b0f1c0c40f1c0f0000f00003c00c4cf1
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 228277547
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03300bc3dc008c3e00f403103c7c000000c0000f0c3d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1316317547
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c0230f80310003c0000f00f1
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 7716317547
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30f8f3e3008c3d3cf4f0200c7cc000f03000003c00fc000f1
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 8996317547
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc433c00c7cc00003c00fc0003c
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e3cf8f0230f4f3d3008cc2
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 10276317547
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30f8f3e0c08f3d3008f0203c403c00c7f000003c00f300c3d
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 15396317547
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c0230f80310003c0000f00f1
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 16676317547
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c0230f80310003c0000f00f1
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 20516317547
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc403c0cf0031f3003c00003c00fc03fc0
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f08c3e3cf8f0230f4f3d3008cc2
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 21796317547
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fff003103c7c3c0003c0000f3cfc
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e33f4ffd3008cfe
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 23076317547
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7fc000f3f000003c000c03cc0
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e3cf8f0230f4f3d30083c2
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 3879397547
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c0c4c31f0c4c3cf0f003c0003000c0f0031
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00ff008c3ef0fbccd000b0cdf3c40cd3334c02
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 10279397547
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc3e003cc02f334002f0080cdf0c40f1f0f000000f0c3c00c4ccd
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 23079397547
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdf3c40cdfcc4031f0c40f13cf3c3c0cf003c000030030f3f3c
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33ffcfbc3e3cf803ff3080c23308f02300bc02fc08c3e
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1319437547
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55a1a86dc5cd666a1b7000021a86dc000066a1b70ab7350d8509adcd43614005599a86dc9adc033614000700cd8502adc033614005580066cc0000000040000000086945cd60019b30007350d850
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad4368b4ab9b50da2d2ae603368b5735b50d9a1000a03368b66b980cda2d5cd6033668405580009a101560336684000350d28100000008a04000010d2815cd60002664055b50d9a1
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594944554716) c402tll c402tlr
noncomputable def c402trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26b999a85b6000a66a16d8ab999a85b69ae600196d8002800040a2ae600196d800280085b62ae60000c08055a1b0bb95cd686c2ee573599b0bb9000066c2ee405599b0bb9000086c2ee66b98000302
noncomputable def c402trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15686d1d3d735a1b474f015666d1d3c00019b4717000086d1c5d73599b474f2aeed43510a6bb80cd442002ed43510800b80cd4422ae686a16da6b9a1a85b62aee033510a6bbb50d442
noncomputable def c402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706381238) c402trl c402trr
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661190523437) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd434066a1a8335000200030000), (unpackWindows 6 3 5 0x26b995735cd602ac0028000), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594944554716) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402trl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402trl.values = true := by
  decide +kernel
theorem c402trr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402trr.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706381238) c402trl c402trr (by decide +kernel) c402trl_closed c402trr_closed
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661190523437) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 2599437547
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e00c3c30cd0c00bf002000c4f03100000003c3c0f000f1
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 3879437547
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c430cd3f0c4f031030c4f3313ccf00c3c3f0f0003c0000003003c0f00031
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3e00c3ffcc2fc3080cc20c0f83302fcc083c020c00bf002ff00800c2
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 7719437547
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331003c400313c0c4fc313c0f0fc3c000000c00000f0f33c
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e00c3ff0c2ff308303e0f00bfc020f3343002fc00bf302
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 8999437547
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc400f13c0c40c313f0c4fc3c3ccf0f03c00000003c030f00031
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f8030ffc30bfcc20c0fbfc020cc0bf0020f33430020f00bf302
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 10279437547
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c334f0313f0c4f3313f0f0f33c00000003c3c0f00031
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e00c3ff0c2ff308303e0f00bfc020c00bf0020300bf302
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 15399437547
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c7f031003c430f1fc0f0003100000003c3c0f0f031
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff03e00cfc333ffc008303e3c337f0cd0c008f03e
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 16679437547
noncomputable def c409tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd85ca040005e1728100000008a0405580066cc5cd60019b30000010d28101570bc2ef173599b0bbc00010bc2ef000019b0bbc000000004000000008694015666c2ef1735c2f0bbc
noncomputable def c409tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156d85e705735b6179c101560336704ab9de17a2d9ae7785e8b573580cd9c19ae6d85e8b4002b617a2d2ae6d85e8b4ab980cda2d0156000268400280cda2d9ae603368b4002de17a2d
noncomputable def c409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909264281) c409tll c409tlr
noncomputable def c409trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9aded85e148007de17852001ed85e148ab780cd8529ade0336148ab7b617852000a00216d8ab980065b69ae600196da6b980003025cd7785e704ab98000302000a000102800780cd852
noncomputable def c409trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55c2f47cf5cd70bd1f3c05599b47cf000066d1e5c00042f47975cd666d1f3c002c2f05de2ae70bc1778ab999b05de9adf785e14800299b05de9ae666c177a6b9c2f05de
noncomputable def c409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736551336018) c409trl c409trr
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23049894337) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc2ed85e17819b0019a00200030000), (unpackWindows 6 3 5 0x26b995735cd602ac0028000), c409t⟩
theorem c409tll_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tll.values = true := by
  decide +kernel
theorem c409tlr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tlr.values = true := by
  decide +kernel
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909264281) c409tll c409tlr (by decide +kernel) c409tll_closed c409tlr_closed
theorem c409trl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409trl.values = true := by
  decide +kernel
theorem c409trr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409trr.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736551336018) c409trl c409trr (by decide +kernel) c409trl_closed c409trr_closed
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23049894337) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 20519437547
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabab711bfc00000008a04000739b69401560019b53f3580066d4000188a1a500005ddb69400000000400000371110000000021a500003b9b694
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15788ddd54055b711aa1000a03370b6bf980cdc2d0001cdb4a07f358000a9900000434a04000450d2810000edb4a040558000aa1
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102900353) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00216d8002800040a000adc4502abf980065b60157ce739b4aba800030201571bbb9b4055dddce6d0156ee739b66ba8000302
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d7e66e233c002dddcdaf000aee736bc002f39cdaf2aea66e3f1800019b8897000b776d6d8002bb9b5b6000bce6d6d8002c6eedaf
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774014390) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1606184393185) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1ce71dce5ddce736ee6eeed99b8c46edc4637700cdc45000200030000), (unpackWindows 7 3 5 0xbafcabad7f3fcd602ac0028000), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102900353) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774014390) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1606184393185) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 21799437547
noncomputable def c411tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1560002684000368f2810000fa3ca06f158000999bc560019b30000000228100000000400000000869401560019b30000010d281
noncomputable def c411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2de2da3e97405bbe8f8d1bc6efa3e344002b68fa5dbc6e033634405bb68f8d12de203368b637880cda2d016e0336346f1bb68f8d1
noncomputable def c411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671930925) c411tll c411tlr
noncomputable def c411trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa66d2ef8b7880065b68de200196d800280085b62ae60000c0a2b98000302000afa3e974b78be8fa5d8de2fa3e974002800040a
noncomputable def c411trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6f47d1f1c05b99b47c7bc6e66d1f1c05bd1f47c78de347d2ef800019b47978de266d2ef8002d1f4bbe2de347d2ef800051f4797
noncomputable def c411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788287671230) c411trl c411trr
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437585369693) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa3e866d1f47b68f019a00200030000), (unpackWindows 8 3 5 0xbc6e02de37896f1bc5602ac0028000), c411t⟩
theorem c411tll_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tll.values = true := by
  decide +kernel
theorem c411tlr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tlr.values = true := by
  decide +kernel
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671930925) c411tll c411tlr (by decide +kernel) c411tll_closed c411tlr_closed
theorem c411trl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411trl.values = true := by
  decide +kernel
theorem c411trr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411trr.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788287671230) c411trl c411trr (by decide +kernel) c411trl_closed c411trr_closed
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437585369693) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 23079437547
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf331003c40c31000c4f0313f0c40c3c3f0f0003c0000003003c0f0f33c
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3e00cfffcc2fc3080cc20c0fbfc020cc0bf0020f33430020f00bf302
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 20519477547
noncomputable def c413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc00ff033fc3cff030fc00000003c3c0f0f0fc
noncomputable def c413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd0c3f4f0fd00ff400f13fff000313c0c40ff1
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c413tll c413tlr
noncomputable def c413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f0c0f833fe0fff8300203ff43ffd3fff7f002
noncomputable def c413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffcffc3fff3fffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c413t⟩
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tll.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlr.values = true := by
  decide +kernel
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trl.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trr.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 1319517547
noncomputable def c414tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc400fc303f3c0fcf00f0f03c00000003c300f3f03c
noncomputable def c414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f100fc433f13cfc4f0f1fc0c400f10c3c7f0f1
noncomputable def c414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c414tll c414tlr
noncomputable def c414trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03efc008303e3c0fbf0fdfc0f430fd3c3f43002
noncomputable def c414trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf00f3c33cf3cf3cf0cf3c3fbf0fe0c33ff0cf
noncomputable def c414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c414trl c414trr
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c414t⟩
theorem c414tll_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tll.values = true := by
  decide +kernel
theorem c414tlr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tlr.values = true := by
  decide +kernel
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c414tll c414tlr (by decide +kernel) c414tll_closed c414tlr_closed
theorem c414trl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414trl.values = true := by
  decide +kernel
theorem c414trr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414trr.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c414trl c414trr (by decide +kernel) c414trl_closed c414trr_closed
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 7719517547
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c4ff31000c4f031030c40c3c3f0f0003c000000f003c0f0ff3c
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f803cfffc0bf3c20c0f83c02ff00830020c3f43cfdfc0083f02
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 10279517547
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff31003c400313c0c4fc313c0f0fc3c000000c00000f0ff3c
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e00f3fff02fcf08303e0f00bfc020f3f43002fc0080f02
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 15399517547
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e00ffc30fd0c00bf002000c4f03100000003c3c0f000f1
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 16679517547
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f430020c3f4f03dfc0f4f0fdfc0c400313c0c4f03c00000003cfc0f000f1
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03ff3c3fff0ff0cffcf0fefc3fbf03e0c0f8f03e0c3f830ff
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 20519517547
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55b6af9a1000a0336ab40003d0d28100015788a04000010d2810156000268405580066cc0156d8ddb3000000086940000000040000036af100000157a1a500000002281
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xab999b1be72ae776c6f9c00019b57972ae666d72f8ab9ddb5cbe000176d5e5c002b6af40a000a00216d8ab980003025cf2033635573cc6ed8d5000a0001028002d5e85b6
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745462445) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6c6f76d4cdaddb13362dabe37680cdabd000200030000), (unpackWindows 4 3 5 0x2ae602ac0028000), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745462445) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 23079517547
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff31003c40c31000c4f0313f0c40c3c3f0f0003c000000f003c0f0ff3c
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3e00fffffc2fcf080fc20c0fbfc020fc0bf0020f3f430020f00bff02
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 3882597547
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e003c002300bc0200c40f1000003c30f00cd
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 7722597547
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc02f008c3e00c40f1000003c30f00cd
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 10282597547
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e003c002300bc0200c40f1000003c30f00cd
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 20522597547
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340310cc40f130f033c00000c000f0f3c
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f8f3e00fccc2f008f02fc0bcc2
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 23082597547
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c40f10334c3c000030000f0f3c
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e00ffcc23c0bf020308c3e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 106637547
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf00310cc4c3c00000c000f033c
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f308c3e3cfbf02300bc023c08cc2
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 170637547
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc02f008c3e00c40f1000003c30f00cd
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 234637547
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4c3c000030000f0f3c
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3e3cf80c2f008f02fc0bcc2
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 426637547
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30330f8f3efc0bc023c0bcc2033403103c4c3c000003c3cf0c02
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 490637547
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30330f8f3efc0bc023c0bcc2033403103c4c3c000003c3cf0c02
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 554637547
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc3e3cfbf02f008f02f30800203c40cd3cf000000f0c3c00c4c02
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 618637547
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf3e000fcc23c0bf0230f8c0203c40cd3cf000000f0c3c00c7c02
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 746637547
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f3c00c40f1330003c0000c003c00c3c
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3e3cf80333c0bf020334c02f00bcc2
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 874637547
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c433c000003c30f0f3c
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc3e3cf8cc2f008f02fc0bcc2
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 1066637547
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf00310cc4c3c00000c000f033c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f308c3e3cfbf02300bc023c08cc2
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 1130637547
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33330f8f3efc0bc023c0bcc2033403103c4c3c000003c3cf0c02
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 1194637547
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4c3c000030000f0f3c
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc3e3cf80c2f008f02fc0bcc2
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 1258637547
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203c40cd3008f3c000003c30f0031
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccc3efc0bcc2ff08f3e
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 170717547
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc02f008c3e00c40f1000003c30f00fd
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 234717547
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc02f008c3e00c40f1000003c30f00fd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 426717547
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403103c4c3c000030000f0f3c
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3e3cfbcc2f008f02fc0bfc2
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 490717547
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300833103c40fd0cf0f3c000003c30f0031
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff08c3e3cfbcc23c0bf023308fc2
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 554717547
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080f103f4f3c000003c30f0031
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3e3cfbcc20c08f02fc0bfc2
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 618717547
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203c40fd3008f3c000003c30f0031
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cc3efc0bcc2ff08f3e
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 746717547
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0fccc0203f43fdf008ffc00c4c3c000003c33f00f1
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1066717547
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40310cc40f130f033c00003c000f0f3c
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc230f8f3e330bcc2f008f02fc08fc2
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1194717547
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c40f103f4c3c000030000f0f3c
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3e3cf83c23c0bf02f30bfc2
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1258717547
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc02f008c3e00c40f1000003c30f00fd
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 109813547
noncomputable def c449tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00f303c30f330000030000c030c0
noncomputable def c449tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc4031ccf0f3cfcf0c31
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c449tll c449tlr
noncomputable def c449trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08c02f008ccd33c7cf10337ccd
noncomputable def c449trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf3ef308c3ef0fbf3e
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tll.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlr.values = true := by
  decide +kernel
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trl.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trr.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 109821547
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf0c3cf0f033cc30003c0003000cc0303c
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7f3103c4cf1f0c4331fcf003130c4f31
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008ccdf334c023c37f0d3037c0d0c340cd
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ff0330fbc3efc08cc2f308f3e
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 109829547
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cc0f0c3cf0f30c00003000cc0003c
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c7c31fcf003130c4f31
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc20c08f02fc08c020334ccdf337c02
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330ff3ef0f833e3cfbc03
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 173765547
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00cc0233c7cf130fb03103c703c000003c00c70f1
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 237813547
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f3c3cfc0003cc0f0300cc00c000003000f000f00
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c400d03c70f133c703130c7f3cccf0f3c00c7c31
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02300bc02cc08ccdf3340cd3037c0dc337002
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cf3efcfbc3ec0f8c3eccf8c03
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 237821547
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00f0023037c0d300803103c7c000000c0000f000d
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 237829547
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1003403c0000c00f000031
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c03e000b0023008c3e
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 237877547
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03300bc3dc008c3e00f403103c7c000000c0000f0c3d
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 429813547
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff0330f8c023c08f3e03c4f3c00c403c000030030f00cd
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 429821547
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40310cc433c000003c30f0f3c
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cc3e3008f023308f3e
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 429829547
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff0330f83023c08f3e033403103c4c3c000003c3cf0c02
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 429837547
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc30c0ff033cf8f0230fbc03033403103c4c3c000003c3cf0c02
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 429893547
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40310cc40f130f033c00003c000f0f3c
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30cc3e3c08cc23f08f3e
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 429909547
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403103c4c3c000030000f0f3c
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30cf3e3c083c230fbc03
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 429917547
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403103c4c3c000030000f0f3c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc30f0fc033c08c3e3cfbf03
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 493813547
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0230f80f1000003c00c4c0d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 493821547
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033034c0230f80f1000003c00c400d
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 493829547
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03300803e30f800d3034031000003c03c4002
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 3181765547
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f30fbcf1300bc3ec3c703103c703c000003c00c4cf1
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 8301765547
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0f1000003c00c4c02
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 10861765547
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f30f8c03f00c0023008031000003c03c403e
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 23661765547
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fef00c0f1000003c00c4c02
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 749813547
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3103c4f3cf0f033cfcf3cc000f03000003c00fc00c3c
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33f3ccf3e3c08c3ef0ccccdf337f0df034f0d0334c02
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 749821547
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0ccc0df034c0200c40f10003c0000f000d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 749829547
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc3e300803ef0f80f1303403c0003c0000c7c0d
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 749893547
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf31003c7fffcfcff03ffc000c40f3c0c3f00fc000003f000000f3f0fc
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f33ffcc3f3e0ff08303e3c0ccfffd0c008f3fd3c0f403fd03ff433c2
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 813813547
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0df3c7c0dfcc4031f0c40f13cf3c3c0cf003c000030030f3f3c
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3fcfbc3e3cfbc33f308f02fc08c023337ccdf008c3e
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 813821547
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c000003c30f033c
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34c0df037cf10cc7f3103c400d
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c0bccdfc340cd3334c02
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fcccf3ef308c3ef0fbf3e
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 813829547
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfc340cdf3c7f3103c7c0d00c4f3cfcf0c3c000003cf0f3c31
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fccccf3fcf833e3cfbc3330fbf02f308302300bc023c0bc3e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 877813547
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccdfcf003103c7c3c0cf003c000030030f0f3c
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf33cfbf3ef0cfcc230f8f02300bc02fc0bc3e
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 877821547
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3430d3c34c0d03c400df0340313cf3f3cf0f000000f0c3c0cf0331
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cff333cf8c3ef0fbf3e3308f02fc08c023337ccdf00bcc2
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 877829547
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008ccd03c40cdf334f3cfcf0c3c000003cf0f0031
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfbc33fccfc3e0cfbcc23c0bf0230f8f3e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 1069781547
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0cc0cd0f34c0200c40f1000003c33f000d
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1069813547
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3c08c3ef0cc3cd00c40f133f00000c0003c3ff0c02
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1069821547
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd00c433103c4cfc000003c0cf0ffc
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e3c08cc23f08f3e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 1069829547
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3c08c3ef0ccc0203c43cd3ff000000f0cfc00c4302
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 1069837547
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340310cc40f10cf0cfc00000c000f0ffc
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc333fccfcf330f8f3e3c08cc23f0bc33
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 1069853547
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff4c0230f8031000003c33f00f1
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 1069861547
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4031f0c40f1f0f0cfc000003c30f3cfc
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc02f008c3e0ff4ffd03f4cfdf3f7ffd
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1069893547
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40310cc40f10cf0cfc00003c000f0ffc
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e3c08cc23f08f3e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1069909547
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff403103c4cfc000030000f0ffc
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e3c083c230fbc33
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1069917547
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40310cc40f10cf0cfc00003c000f0ffc
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff33f3cc3f330f8f3e3c08cc23f0bc33
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1133813547
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f0230fbc333f340f1333433c000003c00c4c02
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1133821547
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f0230fbc333f3430d3334031000003c03c4c02
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1133829547
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3020f34fcd30080f1000003c00c4ccd
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3330f833e3cfbf33
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 3757765547
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef0cfc3e3008c3e33f8cf103c70f100c400000f303cc0c7cf1
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 12717765547
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f8f020308c3e00c40f1000030000f0c02
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f3c3ff0ff3cc00f00cfc33fcccc0f
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 25517765547
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe0f08c3e3cf80f1300803c000030000c4f02
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 8941765547
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffcccf3ef0cfcf33c080f1300833c000003c00c4c3e
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 11501765547
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0c08f0230f80f1000003c00c4c02
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffccccf0f3fcf3f0cff3333ccff3
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 24301765547
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f83fef0cc0f1000003c00c4c02
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 15421789547
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80ff000b00230080f1003403c0000c0000c4c0d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 18109765547
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f30fbc3ef00fc3f
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 18493765547
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fc0f1000003c00c4c02
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 19133765547
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8c3e33f80f1000003c00c4c02
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 7809061587
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c43331000c43031030c40c3c0f0f0003c0000003000c0f0333c
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf3c308fcc20030cfc020cc08f002030f430020f008f302
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 10369061587
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331000f400310c0c43c310c0f03c3c000000c00000f0333c
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333cf0c23f30800c33f00803020c008f0020f008f302
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 23169061587
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c43f31000c43031030c40c3c0f0f0003c000000f000c0f03f3c
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff00f08f3c20030cfc020fc08f002030f430020f008ff02
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 24449061587
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7c3d00f4c3d03f403130c4c3c000003cf0f3c31
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0c30f0cc023ff7ffdf0080ff
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 129077587
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30ccc33008c03030f03100f703c000003c00c703d
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 135501587
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330fc0ec0f4c0230380c3
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 138701587
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f0023008c0e00c40f10000c0000f003d
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 141901587
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330fc0ec0f4c02303b003
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 173901587
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330fc3ec0f4c0230fbc03
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 228277587
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0200f8c0300c403d0000c0000f3002
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 228293587
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc403c0cf00c00000c003c00cc0
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e0cf8f0200f433d3008cc2
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 228309587
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc300f833e3c0833d30080c200c4cc000f03000000c003c0003d
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 5351365587
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c003f00803e030cc310008c3c000003c00c4c02
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 7911365587
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc4cf1f0c403130c4f313cf3c3c0cf003c000030030f3f3c
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0c30cfbf3e033fcc200f8f02300bc02fc0bc3e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 10471365587
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c4c02fcc7c313cc4cf100c4f3cfcf0c3c000003cf0f0c31
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0c33cfbf3e033c03ef0fbf020c08f02f30833e
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 11751365587
noncomputable def c519tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313cf3f3c00c4c3c000030000f3c3c
noncomputable def c519tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02300bc020c0bcf13cc7f3133c4002
noncomputable def c519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c519tll c519tlr
noncomputable def c519trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fcf80030c0fc3e030bcc200f833e
noncomputable def c519trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c519trl c519trr
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c519t⟩
theorem c519tll_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tll.values = true := by
  decide +kernel
theorem c519tlr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tlr.values = true := by
  decide +kernel
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c519tll c519tlr (by decide +kernel) c519tll_closed c519tlr_closed
theorem c519trl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519trl.values = true := by
  decide +kernel
theorem c519trr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519trr.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c519trl c519trr (by decide +kernel) c519trl_closed c519trr_closed
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 23271365587
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c43f31000c43031030c40c3c0f0f0003c000000f000c0f03f3c
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff000f80c3e0030cff0200f08fc023c0083c020fc08f3c2
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 237773587
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0200f8c0300c400d0000c0000f3002
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 237781587
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0200f8c0300c400d0000c0000f3002
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 237789587
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030f002300803e00c400d0000c0000f0002
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 237797587
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3300803e000c00d000803c0000c0000c7002
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 237813587
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0200f8c0300c400d0000c0000f3002
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 237821587
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0200f8c0300c400d0000c0000f3002
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 237829587
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030f002300803e00c400d0000c0000f0002
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 237837587
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3300803e000c00d000803c0000c0000c7002
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 237853587
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0200f8c0300c403d0000c0000f3002
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 237869587
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0200f8c0300c403d0000c0000f3002
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 237877587
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0200f8c0300c403d0000c0000f3002
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 237893587
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf4003d300f40031000f0033c00cc43cc0cc3000cc00030000000c00330000c3033cc0
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf30c0cc30f30c30c3cc00c00c3cc30cc33e300f8033e0f308c0020c00830c2000f83003
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 237909587
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f4c002000c40c31000f43300000f03c0000000300000c000c3c
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c00c3030f830030f00c00c230308c302330083c020cc08003e
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 237917587
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0200f8c0300c403d0000c0000f3002
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 15617093587
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc0c3300bc020f0c03130c4c3c000003c03f0c3d
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 22023365587
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc300ff0c3303bc0e030ccc3
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 22474565587
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00ff3003830023c00830ce00fc400310c0c4003c00000c0000c0f30002
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 11008973587
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4f3c00c4c31c30003c0003000cc00c3c
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc0bcc203cc3023c34c02f008f02
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 23808973587
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c403c30f0f3ccc030c000030000c033c0
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303ffcc20f0bfc2f008f023034f0d300bf02
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 768981587
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf330080f3c3cf031303703c000003c00c7c0d
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 768989587
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc002c008c0200c400d0000c0000f0c0d
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 9728997587
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330d0c037300d0ccc7303100cc73331cccf0033c0ccf0303c00000003ccc0f00031
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf333ccc0f3033cc00cf300cc3cc23f30830c20c008f0023c30800f3
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part054
