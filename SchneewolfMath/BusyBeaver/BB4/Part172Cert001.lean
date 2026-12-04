import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def c100M : Machine 4 := unpackMachine4 728709457
noncomputable def c100tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27ba807ccd801eb07733627ba833ccb09eebccf32c007a807ccd89eea00032c27ba807ccb000000000600a74800018001ea00032c27bac1dccb0
noncomputable def c100tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd560000a04bbac1dc5e42eea0cf1790bbaf33c5e49eebccf3360bba80005e401ea0cf33627ba833ccd801ebccf3360bba807c5e4
noncomputable def c100tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2730191867096) c100tlll c100tllr
noncomputable def c100tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3755e79684d0176c83b9577558f8c84ddd56ee32137755e78c84d0000ee5a0556538003e2500019e58a04000000c815dd563e5a057755800c84d
noncomputable def c100tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd56c83a7c4003e799e555cf79e6795775580039f15cf63e67954003bb99e55000e006795573d8019e55000e3e6795573dbb99e55
noncomputable def c100tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25193147989) c100tlrl c100tlrr
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c100tll c100tlr
noncomputable def c100trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ab2807cb1e00000cf2c7800072d0382000a000183aab9800060edd579e667c6ab28000382dd5600667c77558f999f1dd56ee667c40000190382
noncomputable def c100trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaae601f1998002833cdda000bccf376aab98000666aae606436eaab9f190dba2eea0641cb8bbaf19072e2eebcb41cbaab9f2d0dba
noncomputable def c100trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120834846) c100trll c100trlr
noncomputable def c100trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5cf6ee32b0c003800cac35cf60032b0d73d8f8cac3aae60cf2dbaab9f33cb6eaae60cf199aab9f33c666000b0772db96538000483
noncomputable def c100trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1779e66bcc05d8019af301763e66bcc05dbb99af35cf6ee5ab0c003e796ac3000e3e5ab0d73d8f96ac3000eee5ab0d73de796ac3
noncomputable def c100trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1597165324995) c100trrl c100trrr
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936081860198) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3802616883697) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x399e033c83b801f33ccbb991f3200673cb3b961f2dcb438c80190b41cc83b3c63b8c1f1800300018000), (unpackWindows 10 3 5 0x173d80bb2eeb55cf755aca7000f55940028000), c100t⟩
theorem c100tlll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlll.values = true := by
  decide +kernel
theorem c100tllr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tllr.values = true := by
  decide +kernel
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2730191867096) c100tlll c100tllr (by decide +kernel) c100tlll_closed c100tllr_closed
theorem c100tlrl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlrl.values = true := by
  decide +kernel
theorem c100tlrr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlrr.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25193147989) c100tlrl c100tlrr (by decide +kernel) c100tlrl_closed c100tlrr_closed
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trll.values = true := by
  decide +kernel
theorem c100trlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trlr.values = true := by
  decide +kernel
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120834846) c100trll c100trlr (by decide +kernel) c100trll_closed c100trlr_closed
theorem c100trrl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trrl.values = true := by
  decide +kernel
theorem c100trrr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trrr.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1597165324995) c100trrl c100trrr (by decide +kernel) c100trrl_closed c100trrr_closed
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936081860198) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3802616883697) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 728709497
noncomputable def c101tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ae600017726b982fabb89ae7abeaee0079e9dabd001e60002ec26b9807abb8000000006026b480001809ae600016326b9e9dabb8
noncomputable def c101tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812e660be97726b9eafa5dc2e67abe9770b99e9da5dc9ae601e9770b99807a5dc9ae7a7697726b982fa5dc
noncomputable def c101tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797119088092) c101tlll c101tllr
noncomputable def c101tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3335bb4ed4dccd63d3b53405c8f4ed4d5cd6ed3b5373358003d25000000320540003b548155cd6000f4957358f4ed4d
noncomputable def c101tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3335bb57d4dccd63d5f534003bb57d4d5cd6ed5f5340038017d4d5cd77d3b537335df4ed4d01737d3b5357358f57d4d
noncomputable def c101tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24892468557) c101tlrl c101tlrr
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99959425) c101tll c101tlr
noncomputable def c101trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b9e9da72e0001abea87a6b9807a72e2e6601e9cb8002800060eccd77d5f53400001903820001aa40e0800002faa1e
noncomputable def c101trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bb549c35cd6000120f3358000483000e003270c002eafacd29ae7abe9cb8b99eafa72e000a0beb348002e9daa66
noncomputable def c101trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797230081838) c101trll c101trlr
noncomputable def c101trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x333580179eb5cd77d3a7af335df4e9eb5cd6005e7ad735bb4e9ebccd6000e7ad7358f4e9ebccd63d3a7af335bb4e9eb
noncomputable def c101trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5cdf579eb0172ed5e7ad735df579ebccd77d5e7ad735bb579eb5cd63d5e7af3358f579eb01723d5e7af335bb579eb
noncomputable def c101trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24830376427) c101trrl c101trrr
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909276651) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1595009236301) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1abe817d69da00f57d5ddab8f57002eed52fa73b4e1e9c00300018000), (unpackWindows 8 3 5 0x1725cce6b9e66b5cd6001c0028000), c101t⟩
theorem c101tlll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlll.values = true := by
  decide +kernel
theorem c101tllr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tllr.values = true := by
  decide +kernel
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797119088092) c101tlll c101tllr (by decide +kernel) c101tlll_closed c101tllr_closed
theorem c101tlrl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlrl.values = true := by
  decide +kernel
theorem c101tlrr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlrr.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24892468557) c101tlrl c101tlrr (by decide +kernel) c101tlrl_closed c101tlrr_closed
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99959425) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trll.values = true := by
  decide +kernel
theorem c101trlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trlr.values = true := by
  decide +kernel
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797230081838) c101trll c101trlr (by decide +kernel) c101trll_closed c101trlr_closed
theorem c101trrl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trrl.values = true := by
  decide +kernel
theorem c101trrr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trrr.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24830376427) c101trrl c101trrr (by decide +kernel) c101trrl_closed c101trrr_closed
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909276651) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1595009236301) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 728709537
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df0340f13ff3ffc00c43f1
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0e00c8c32f334fcdff34f32
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33fc38cce3f3bc33
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 728709557
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337c0d333400d00c40f13037cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc33fc38c333ccc30e303bc0e3ccbfcd00c8c320038f0e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 728709577
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdfc34ccdf33430d0034c0df034f0d
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c3800e00c8c323cc8c0e
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33f338fceff3bc33
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1048709437
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c400d3037ffc33f3cfc3ff0031
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3cc800e3038032f334fcdff34c32
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333c3bf0e30ccf33
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 2456709217
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ccf00ffc03830f20c03800ce3c034f0f1000340331000c3c030003c40032
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 15256709217
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccd03034f0cd003c7fff000cc4000dff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3f0fcf33f0f0cc00ce0c0ccf03f0cc38300e0f03830f23ff3400320f3c83f0e
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 89509437
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0e3c3803203343cd0cc80f100f033c33c003030c0f303fc000d
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 14361509217
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fcc0e00c83323c380cd03c400d33c003030c0f303fc03cd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 729509497
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x340c0d0f0f3fff00c0f000f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33003ccfc330fc38f0333cccc300e0f038ffcd3f334f3cd000c8330e
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 7830637217
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f3008c0ef038cf1003403100c303003c4c0d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 14230637217
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f000c30330380cd300bc0e00340f133c4c3000c303000c4c0d
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 21910637217
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f3008c0ef038cf1003403100c303003c4c0d
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 24470637217
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300ffc0e3008c0e000ccf1003403100c303003c4c0d
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 2712237217
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc32303800303c400d00c3c3000c4ccd
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 5272237217
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30c3cc32303800303c400d00c3c3000c4ccd
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 7832237217
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc31003c4fff03f3c0f3f0000c4f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c3c0e0fcc8300e0000c30320f0c833cd0c3343ccd0ff343332
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 9112237217
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd000c40c31003c4f3f0000c0f0303c3c0fff0
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0c038000300c3c33320cf343fcd0c0c83f32
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 10392237217
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c03f303fcc03330000c0f0303f0c0f330
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30340cf1000340c313cfc0fff0000c400f1
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc80c320f0c83fcd033343ccd0cf343032
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c030300c3c3f0e0c0383c0e0cc380003
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 15512237217
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccdf3c400d3037c3103c403100c3c3030c4cf1
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff03800330cbc32303803f
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 18072237217
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370f1003703100c3c3000c40f1
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc30cff00330c8c0e000cc03
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 21912237217
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0d033c4000d030c4fff0000c400f13f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f0fc383c0e0cc3800030fcc83c320ccc83fcd0f33433cd0c0c8300e
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 216237277
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d03370cd03c70f100c0c30303000d
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c00303cb0f2303b003
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 216237297
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d03370cd03c70f100c0c30303000d
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c00303cb0f2303b003
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 216237497
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb00d03370cd03c70f100c0c3030f000d
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c00cc03c3c8c0e000fc03
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 216237577
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3433103c4ffc33f3cfcfff0f3c30f3c3c33c003030c0f303fc3f3c
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfce000ccce3c380ce0f38ff233c83f20cc80cd0f3403203c8c0e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 8150637217
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f3008c0ef038cf1003403100c303003c4c0d
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 14550637217
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0d03c4cf13fc4f30c3c0c3000c3030ccc0031
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30300fff0ef338003303bc0e0334c023c08f0e
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 20950637217
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0d33c43f13fc70f000c733000c303003c00f1
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fff0e333bcce303bc0e3c34c023c08f0e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 22230637217
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f3008c0ef038cf1003403100c303003c4c0d
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1752237217
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10037ff000c40f103c3cf000c3c30fcc03f0
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccce3f380033cc8c0e3334fcd30c8f0e
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 3032237217
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc32303800303c400d00c3c3000c4ccd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 8152237217
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf0e000cf323f34c32303800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 9432237217
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf0e000cf323f34c32303800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 10712237217
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37ff000c40f13cc3f3000c0c30f0c3cf0
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0e000c30330c8f323334fcd00c8c0e
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 11992237217
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf0e000cf323f34c32303800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 14552237217
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37ff000c40f133c3cf000c3c30fcc0ff0
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c380030c0cf320f34fcd30c8c0e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 15832237217
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccdf3c400d3037c3103c403100c3c3030c4cf1
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff03800330cbc32303803f
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 18392237217
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c40f10037cf000c3c30fcc3ff0
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f000ccc33f0cc0e3f34c323cc8f0e
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 20952237217
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3403103c43f103c3cf000c3c30fcc3ff0
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccce3f380033cc8c0e3334fcd30c8f0e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 22232237217
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0e000cf323f34c32303800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 8152717217
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000fc030034c0d00c003103c4c32
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 14552717217
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0034c0d3c3403100c0c303cc00f1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0ff03f30c0033cc8c0e3c3bc03
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 20952717217
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0034c0d0c340f100c00f000c43f1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00ff03f30ccce3cc8c0e3c38003
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 536717217
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c00e3038003003403200c003103c4c32
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 14870637217
noncomputable def c146tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c03cf0f03c033303ccc030f03f0c3cc300f0c03030000c3c0303c0c3c330
noncomputable def c146tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f034330d3c034000d0c0343c0d0cfc43cf13f3c430f10f0c400f13c3c4f3f1
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c146tll c146tlr
noncomputable def c146trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f03bfc0efc038300e3c0383c0e3f00803cd3c0080ccd0033430cd0f334f302
noncomputable def c146trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f00cfc303f03ccc003f030fffcce000cff0cefcc38f0ce3f3380333
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c146t⟩
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tll.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlr.values = true := by
  decide +kernel
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trl.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trr.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 22550637217
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d3c3c4000d0c03400f1000c3c0300c0c430f1
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc0333000fff00e3c008300e3c0380033
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 791437337
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330037c023038c3100c000c30300f1
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 791437357
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0230380f100c0c0c30c400d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 791437377
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e00cfc020008c020038c3103c4c0c00c000c00c400d
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 791437537
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f3103c43f13cf00fc00c03f030f0c31
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c38cce3f3bfc2f00bf02f308c0e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 791437577
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c43313cc433c00c033030f0f3c
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038f0e0338cc2f00bf02030bcc2
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 8471597217
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff008c0e00cc00d00c0c3103c4c0d
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 21271597217
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0fc400d3034f3100c00f030c40f1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccce00ccc0ef00bf02f308f0e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 791757217
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f008c0e03c403030c400d
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 2072237217
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf0ff3c3ff30303c3f0f000cc3f330000c3f030ff0c00f30
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x340cf10cfc43ff10c0c43c31fcfc0cff0fffc000f1
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff320c038f0323f0c8f3323f334f3cd0cc343f0d3c334ffcd
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c00330303c330f3f338f3ce0cc383f0e3c338ffce
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 3352237217
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33400dc034ccdf0c40f100c3c3030c70f1
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc333038033c0cfc33
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 5912237217
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c32c034c0d33340f1c3c4c3100c3c30f0c400d
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fc03c30fcc3c0f3c3ccc3300cf033f0cc00f
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 9752237217
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1000343031fcfc3fff00f0c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c3c0e3fcc8300e000ccf0323f0c8f3cd3c334fccd3ff34f332
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 11032237217
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffcc3f3300ccc0f3300fcc03c303f0c0f030000c03030fc0c3fc30
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0d00334000d0c3c43cf10c03430310f0c7fff0ff3c3f3f0000c400f1
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc323ccc80c320c0c8f0320f0c8f3cd3ff343ccd3c3340ccd3f3340032
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c000f000cc033300c3cfc0e3cc380c0e0c038f00e0f038ff0e
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 12312237217
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1000343031fcfc3fff00f0c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c00330c0383c0e0303cfc323ccc8ffcd3f334f3cd3c0c8ff32
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 14872237217
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f0ff3c033f0fc3c3ff303c3c0fcf0fccc3fc300ccc3f030000c030300f0c03f30
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0d0f034330d0003433f10ffc4300d0c3c43c31003c7fff00ffc0fff00c0c43cf1
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0e0c038f00e3ccc8f0323f0c8ff320ff34f3cd03f34fccd3c3340ccd0cf34ffcd
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f030fc0f33000fc333f000ccf3ce3ff38f0ce3cc38ff0e3f3380333
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 16152237217
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337cf10034c0df0c40f100c3c3030c4cf1
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f00cc03ff0c8c0ef038c3f
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 18712237217
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccdf0c40f100c3c3030c400d
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcf300cfc3333ccc3f
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 22552237217
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c334300d0f0343cf10f0c400f10c3c4000d
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e3ccc8ff320c038f0323f334f3cd3ff34fc32
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc003f0ccfc00333f038f30e3fc380333
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 25112237217
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0cc343f0d0c334300d0f0c400f1000343c0d
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e3ccc8ff320c038f0323f334f3cd3ff34fc32
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00cfc333f0fcfc003f003cc0cf300fcc0c3f
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 793037237
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330ccc0ec037c3200cf0f1f0c40f1f330030c030ccc30c400d
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 793037337
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0ef3cbc32fccbff203c4c313cc4ccc00c030c3f3000d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 793037357
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0ef3cbc32fccbff20034f3103c4fcc00c0ccc30c430d
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 793037377
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3430d3cc40f10fc4fcc00c40cc00c00f03330c31
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f380330c38f0e333bcf2ffc8f32f0c8332fcc8c0e
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 793037537
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f3103c43f10ff0ffc00c03f033f0c31
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c38cce3f3bff2f0cbf32f3c8c0e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 793037577
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3430d3cc40f10fc4ffc30c4cfc00c03f00ff0331
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f380333c38cce0f38ff2ffcbcf2fcc8cf20fc8c0e
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 8473197217
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c38033ffcbf32f3c8c0e3f3400d3334f3100c0c3103c7c32
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 21273197217
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3400d0c34ccd3cc40f100c00f030c43f1
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3338fce00ccc0efccbcf2ffc8f0e
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 793357217
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333338fce303bcf2ffc8f0ef0c800d0c34f3100c0c3103c7f32
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 8534637217
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc02303bc0e33c400d00c303003c4c0d
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 21334637217
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd3034cf10fc4ff103c30f000c3030ccc00f1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fff0e333bcce303bc0e3c34c023c08f0e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 22614637217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc02303bc0e33c400d00c303003c4c0d
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 25174637217
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f303bc0e00cc00d30340f100c303033c4c02
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 2136237217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37ff003c43f103c3cf000c3c30fcc03f0
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccce3f380333cc8c0e3334fcd30c8f0e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 3416237217
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30c8c0e00cc00d00c3c3003c4ccd
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 5976237217
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0e00cc0f30034ccd00c3c3003c4c32
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 8536237217
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c380333cc8fcd30c8c0e0037ff003c7f3000c3c30f3c0ccd
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 9816237217
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf0e00ccf323f34c32303800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 12376237217
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c380333cc8fcd30c8c0e0037ff003c7f3000c3c30f3c0ccd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 16216237217
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337cf10034c0df0c40f100c3c3030c4cf1
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff03803330cbc32303803f
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 18776237217
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c323038ccdf334c320034c0d00c3c3003c7c0d
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f33cfcf300ccc33f0cc03f
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 21336237217
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340f10fc400d03c3cf000c3c30fcc3ff0
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3338fce00ccc0e3f34c323cc8f0e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 22616237217
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c380333cc8fcd30c8c0e0037ff003c7f3000c3c30f3c0ccd
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 25176237217
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc03303ccc0e30c8f323c38ccd03c400df3c0030f0c3f30ffc0fcd
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 1174637437
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf0e00cc0c203343cd30380f100f033c33c003030c0f303fc000d
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1174637497
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x34f331fccc400f1f00f00331000c0003c300f03331
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cfc0ce000cc30330c03800ce0c308f0c2fc308c0ce
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 15255117217
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc33300fcf0e0308c0e00cc0cd03c400d33c003030c0f303fc03cd
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1176237277
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3afe8376f44017a01dbd13afe8076f44017a0ddbd100038192f2400000000602aa38000180efaa0001430fea8000db0
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf5540000e0805eda387f9ebfb68e1fe7d550003b1d0000000ca040005a382810000003245407f001bb55
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4117397243244) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fdf001bada2f7c000eb69fdf0003ada2f7c006eb68bdf0ed1c56000a00018380006ed1c1e01fc0032b29fdf0ed1c56
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe0dda3ec0000192483efaa01da2acbd7eed1ee22f5e3b47b89fd78ed1ee2000bbb47b89fd7eed1ee2
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686628578) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52728706) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1b06ec01d80c96ed11da200300018000), (unpackWindows 12 3 5 0x7f7c5ef807f75fd017bdf55fd797aff554001c0028000), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4117397243244) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686628578) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52728706) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1176237497
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc0333338fcef0ccc0e0c340f203c403030f0f3c0034f0e
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1176237577
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0ce3338c0e03c8cf23c3800d0cc40f13cf003030f3c3cfcf030d
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 2456717217
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f303bc0e00cc00d30340f100c303033c40f2
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 15256717217
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff003c400d33c3cf000c3c30fcc0ff0
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfcf0e3f340f23038033
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 1047133257
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4c0c00c0c3033c0ccc
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0230383fdc0f40fdc3f73fd
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 1176733257
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40f1c3c403d3030ccc00c0c3033c3031
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8c0e33383fdccf40fdc3f73fd
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part172
